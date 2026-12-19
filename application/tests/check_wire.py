#!/usr/bin/env python3
"""Check the adopted wire artifacts; this does not exercise the runtime."""

import argparse
import copy
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
WIRE = ROOT / "proto"
PROTOC = ROOT / ".local/application/native/current/bin/protoc"
MAX_ID = (1 << 63) - 1
MAX_ARGUMENTS = 262_144
MAX_DEPTH = 32
MAX_BODY = 1_048_576
MAX_DISPLAY = 1_047_552

# AlgorithmIdentifier 1.3.101.112 (Ed25519), without parameters. Never use
# these fixture-only seeds for an actual pairing binding or observer key.
PAIR_SEED = b"\x01" * 32
JOIN_SEED = bytes(32)
PKCS8 = bytes.fromhex("302e020100300506032b657004220420")
SPKI = bytes.fromhex("302a300506032b6570032100")


def fixed(hex_text, size):
    value = bytes.fromhex(hex_text)
    if len(value) != size:
        raise ValueError(f"expected {size} bytes, got {len(value)}")
    return value


def counted(data):
    return struct.pack(">I", len(data)) + data


def primitive(value):
    return counted(value["action"].encode("ascii")) + struct.pack(">I", value["version"])


def pair_statement(value):
    advertised = value["primitives"]
    return b"".join((
        b"harness-lanes-pair/1\0",
        fixed(value["exporter_hex"], 32),
        fixed(value["binding_id"], 16),
        struct.pack(">QI", value["binding_version"], value["roles"]),
        fixed(value["instance_id"], 16),
        struct.pack(">QH", value["capabilities"], len(advertised)),
        *(primitive(item) for item in advertised),
    ))


def chunk_digest(chunks):
    # No sorting or normalization. The proof covers even an altered ordinal;
    # admissibility of the observed chunk sequence is checked separately.
    digest = hashlib.sha256()
    for chunk in chunks:
        data = bytes.fromhex(chunk["data_hex"])
        digest.update(struct.pack(">II", chunk["sequence"], chunk["channel"]))
        digest.update(counted(data))
    return digest.digest()


def snapshot_digest(text):
    return None if text is None else hashlib.sha256(text.encode("utf-8")).digest()


def optional(value, encode):
    return b"\x00" if value is None else b"\x01" + encode(value)


def join_statement(value):
    return b"".join((
        b"core3-tool-join/v2\0",
        fixed(value["session_id"], 16),
        struct.pack(">QQQQ", value["execution_id"], value["operation_id"],
                    value["attempt_id"], value["generation"]),
        fixed(value["nonce"], 16),
        fixed(value["owner_id"], 16),
        fixed(value["workspace_id"], 16),
        fixed(value["runner_binding_id"], 16),
        struct.pack(">Q", value["runner_binding_version"]),
        fixed(value["runner_id"], 16),
        struct.pack(">Q", value["runner_incarnation"]),
        fixed(value["observer_id"], 16),
        struct.pack(">Q", value["observer_key_version"]),
        primitive(value["primitive"]),
        hashlib.sha256(value["arguments_json"].encode("utf-8")).digest(),
        optional(snapshot_digest(value["snapshot_text"]), bytes),
        chunk_digest(value["chunks"]),
        struct.pack(">II", value["outcome"], value["final_sequence"]),
        optional(value["exit_code"], lambda code: struct.pack(">i", code)),
        optional(value["signal"], lambda signal: struct.pack(">I", signal)),
        struct.pack(">B", value["truncated"]),
        counted(value["detail"].encode("utf-8")),
    ))


def fixture_key(directory, name, seed):
    private = directory / f"{name}-private.der"
    public = directory / f"{name}-public.der"
    private.write_bytes(PKCS8 + seed)
    subprocess.run(["openssl", "pkey", "-inform", "DER", "-in", private,
                    "-pubout", "-outform", "DER", "-out", public], check=True)
    return private, public


def sign(private, message):
    return subprocess.run(["openssl", "pkeyutl", "-sign", "-rawin", "-keyform", "DER",
                           "-inkey", private, "-in", message],
                          capture_output=True, check=True).stdout


def verify(public, message, signature, *, valid, label):
    result = subprocess.run(["openssl", "pkeyutl", "-verify", "-rawin", "-pubin",
                             "-keyform", "DER", "-inkey", public, "-in", message,
                             "-sigfile", signature], capture_output=True)
    if valid:
        assert result.returncode == 0, (label, result.stdout, result.stderr)
    else:
        assert (result.returncode == 1 and b"Signature Verification Failure" in result.stdout), (
            label, result.returncode, result.stdout, result.stderr)


def check_proof(directory, vector, keys, encode):
    label = vector["name"]
    private, public = keys
    message = directory / "statement"
    signature = directory / "signature"
    statement = encode(vector["input"])
    assert statement == bytes.fromhex(vector["statement_hex"]), label
    assert public.read_bytes() == SPKI + fixed(vector["public_key_hex"], 32), label
    signature.write_bytes(fixed(vector["signature_hex"], 64))
    message.write_bytes(statement)
    assert sign(private, message) == signature.read_bytes(), label
    verify(public, message, signature, valid=True, label=label)

    for mutation in vector["mutations"]:
        changed = copy.deepcopy(vector["input"])
        *ancestors, field = mutation["path"]
        target = changed
        for key in ancestors:
            target = target[key]
        target[field] = mutation["value"]
        mutated = encode(changed)
        case = f"{label}: {mutation['name']}"
        assert mutated != statement, case
        message.write_bytes(mutated)
        verify(public, message, signature, valid=False, label=case)


def check_proofs(directory, vectors):
    pairing = fixture_key(directory, "pairing", PAIR_SEED)
    join = fixture_key(directory, "join", JOIN_SEED)
    check_proof(directory, vectors["pairing"], pairing, pair_statement)
    assert len(vectors["joins"]) == 2, "expected both join presence profiles"
    for vector in vectors["joins"]:
        value = vector["input"]
        label = vector["name"]
        arguments = value["arguments_json"].encode("utf-8")
        strict_arguments(arguments)
        snapshot = snapshot_digest(value["snapshot_text"])
        assert hashlib.sha256(arguments).hexdigest() == vector["arguments_sha256_hex"], label
        assert (None if snapshot is None else snapshot.hex()) == vector["snapshot_sha256_hex"], label
        assert chunk_digest(value["chunks"]).hex() == vector["chunk_sha256_hex"], label
        for sequence, chunk in enumerate(value["chunks"], 1):
            assert chunk["sequence"] == sequence and chunk["channel"] in (1, 2), label
            assert 1 <= len(bytes.fromhex(chunk["data_hex"])) <= 131_072, label
        assert len(value["chunks"]) == value["final_sequence"] <= 2_048, label
        assert value["outcome"] in range(1, 6), label  # AMBIGUOUS does not settle.
        check_proof(directory, vector, join, join_statement)


def encode_record_length(size):
    if not 1 <= size <= MAX_BODY:
        raise ValueError("invalid record length")
    return struct.pack(">I", size)


def record_length(raw, *, fin=False):
    if len(raw) < 4:
        if fin:
            raise ValueError("truncated record length")
        return None
    size, = struct.unpack_from(">I", raw)
    if not 1 <= size <= MAX_BODY:
        raise ValueError("invalid record length")
    return size, 4


CONTROL = b"\x00HL\x01"
PREFACES = {0: struct.Struct(">B3x"), 1: struct.Struct(">B"),
            2: struct.Struct(">BB16sQQQQ16s"), 4: struct.Struct(">B")}


def preface(raw, *, fin=False):
    if not raw:
        if fin:
            raise ValueError("missing preface")
        return None
    kind = raw[0]
    if kind not in PREFACES:
        raise ValueError("unknown stream kind")
    layout = PREFACES[kind]
    if kind == 0 and not CONTROL.startswith(raw[:len(CONTROL)]):
        raise ValueError("invalid Control prefix")
    if len(raw) < layout.size:
        if fin:
            raise ValueError("truncated preface")
        return None
    fields = layout.unpack_from(raw)
    if kind == 2 and (fields[1] not in (0, 1) or any(not 1 <= n <= MAX_ID for n in fields[3:7])):
        raise ValueError("invalid tool mode or coordinate")
    return fields, layout.size


def rejected(label, operation, *args, **kwargs):
    try:
        operation(*args, **kwargs)
    except ValueError:
        return
    raise AssertionError(f"{label}: expected rejection")


def record_stream(raw):
    """Reference cut at FIN, after the stream preface."""
    records = []
    while raw:
        size, prefix = record_length(raw, fin=True)
        end = prefix + size
        if end > len(raw):
            raise ValueError("truncated record body")
        records.append(raw[prefix:end])
        raw = raw[end:]
    return records


def check_framing(vectors):
    for case in vectors["records_at_fin"]:
        raw = bytes.fromhex(case["hex"])
        if case["bodies"] is None:
            rejected(case["hex"], record_stream, raw)
        else:
            assert [body.hex() for body in record_stream(raw)] == case["bodies"], case

    for case in vectors["record_lengths"]:
        raw = bytes.fromhex(case["hex"])
        wanted = case["value"]
        if wanted is None:
            rejected(case["name"], record_length, raw, fin=True)
        else:
            assert encode_record_length(wanted) == raw, case
            for cut in range(len(raw)):
                assert record_length(raw[:cut]) is None, case
                rejected(case["name"], record_length, raw[:cut], fin=True)
            assert record_length(raw + b"\xff") == (wanted, len(raw)), case

    for case in vectors["prefaces"]:
        raw = bytes.fromhex(case["hex"])
        if case["fields"] is None:
            rejected(case["name"], preface, raw, fin=True)
            continue
        fields = tuple(bytes.fromhex(x) if isinstance(x, str) else x for x in case["fields"])
        for cut in range(len(raw)):
            first, second = raw[:cut], raw[cut:]
            assert preface(first) is None, (case["name"], cut)
            rejected((case["name"], cut), preface, first, fin=True)
            assert preface(first + second) == (fields, len(raw)), case["name"]
        assert preface(raw + b"\xff", fin=True) == (fields, len(raw)), case["name"]

        if fields[0] == 2:
            for index, offset in enumerate((18, 26, 34, 42), start=3):
                for coordinate in vectors["coordinates"]:
                    scalar = fixed(coordinate["hex"], 8)
                    value = struct.unpack(">Q", scalar)[0]
                    assert value == coordinate["value"], coordinate["name"]
                    mutated = raw[:offset] + scalar + raw[offset + 8:]
                    label = (case["name"], offset, coordinate["name"])
                    if coordinate["id"]:
                        expected = fields[:index] + (value,) + fields[index + 1:]
                        assert preface(mutated, fin=True) == (expected, len(raw)), label
                    else:
                        rejected(label, preface, mutated, fin=True)

    body = b"\x80" * MAX_BODY
    assert record_stream(encode_record_length(len(body)) + body) == [body]
    rejected("one byte past the frame ceiling with data present", record_stream, b"\0\x10\0\x01" + body + b"x")


def utf8_without_nul(text):
    if "\0" in text:
        raise ValueError("NUL in text")
    return text.encode("utf-8", errors="strict")


def strict_arguments(raw):
    if not 1 <= len(raw) <= MAX_ARGUMENTS or b"\0" in raw:
        raise ValueError("invalid argument byte length or NUL")
    text = raw.decode("utf-8", errors="strict")

    # Bound container nesting before invoking the grammar parser; escaped
    # quotes do not end strings. json.loads checks closing tokens and syntax.
    depth = 0
    quoted = escaped = False
    for c in text:
        if quoted:
            if escaped:
                escaped = False
            elif c == "\\":
                escaped = True
            elif c == '"':
                quoted = False
        elif c == '"':
            quoted = True
        elif c in "[{":
            depth += 1
            if depth > MAX_DEPTH:
                raise ValueError("argument depth exceeded")
        elif c in "]}":
            depth -= 1
            if depth < 0:
                raise ValueError("extra closing token")

    def object_pairs(pairs):
        result = {}
        for key, value in pairs:
            utf8_without_nul(key)
            if key in result:
                raise ValueError("duplicate decoded object key")
            result[key] = value
        return result

    def invalid_constant(token):
        raise ValueError(f"invalid number: {token}")

    # Only grammar/profile here. Do not turn number tokens into floats or
    # apply a made-up application primitive schema to these review vectors.
    root = json.loads(text, object_pairs_hook=object_pairs, parse_constant=invalid_constant,
                      parse_int=lambda _: None, parse_float=lambda _: None)
    if not isinstance(root, dict):
        raise ValueError("arguments must be exactly one object")

    def check_strings(node):
        if isinstance(node, str):
            utf8_without_nul(node)
        elif isinstance(node, dict):
            for value in node.values():
                check_strings(value)
        elif isinstance(node, list):
            for value in node:
                check_strings(value)

    check_strings(root)


def check_arguments(vectors):
    for case in vectors:
        if "hex" in case:
            raw = bytes.fromhex(case["hex"])
        else:
            raw = case["text"].encode("utf-8") + b" " * case.get("trailing_spaces", 0)
        if case["valid"]:
            try:
                strict_arguments(raw)
            except ValueError as error:
                raise AssertionError(case["name"]) from error
        else:
            rejected(case["name"], strict_arguments, raw)


def validate_display(raw):
    if not 1 <= len(raw) <= MAX_DISPLAY or b"\0" in raw:
        raise ValueError("invalid display byte length or NUL")
    raw.decode("utf-8", errors="strict")


def encode_protobuf(protoc, message, text):
    return subprocess.run([*protoc, f"--encode=relmoor.wire.{message}", "harness.proto"],
                          input=text.encode("utf-8"), capture_output=True, check=True).stdout


def decode_protobuf(protoc, message, body):
    return subprocess.run([*protoc, f"--decode=relmoor.wire.{message}", "harness.proto"],
                          input=body, capture_output=True)


def check_protobuf(directory, vectors, compiler):
    protoc = [compiler, f"--proto_path={WIRE}"]
    subprocess.run([*protoc, f"--cpp_out={directory}", "harness.proto"], check=True)

    for message, text, expected_hex in vectors:
        actual = encode_protobuf(protoc, message, text).hex()
        assert actual == expected_hex, (message, text, actual)

    return protoc


def frame(body):
    return encode_record_length(len(body)) + body


def single_record(raw, *, fin=True):
    records = record_stream(raw)
    if not fin or len(records) != 1:
        raise ValueError("exactly one complete record plus FIN required")
    return records[0]


TYPED = {
    ("control", "request"): {2, 8, 17},
    ("control", "reply"): {2, 6, 11, 13, 16},
    ("session", "request"): {3, 4, 5, 7},
    ("session", "reply"): {3, 4, 6, 13},
    ("rpc", "request"): {3, 6, 9, 10, 11, 12, 14, 15},
    ("rpc", "reply"): {3, 5, 6, 7, 8, 9, 14, 15},
}


def typed_body(body, lane, direction):
    if (not 17 <= len(body) <= (8192 if lane == "control" else MAX_BODY)
            or body[0] not in TYPED[lane, direction] or body[1:17] == bytes(16)):
        raise ValueError("invalid typed header or lane")
    return body[0], body[1:17], body[17:]


def proto_bytes(raw):
    return '"' + "".join(f"\\{n:03o}" for n in raw) + '"'


def check_typed(protoc, lanes, pairing):
    request_id = fixed(lanes["request_id_hex"], 16)
    assert any(request_id)

    def check_record(lane, direction, opcode, message, text, expected_hex):
        raw = bytes.fromhex(expected_hex)
        child = encode_protobuf(protoc, message, text)
        assert frame(bytes([opcode]) + request_id + child) == raw, message
        assert typed_body(single_record(raw), lane, direction) == (opcode, request_id, child), message
        if message == "OpenSession":
            decoded = decode_protobuf(protoc, message, child)
            assert decoded.returncode == 0 and (b"attach: true" in decoded.stdout) == (lane == "session"), message

    p = pairing["input"]
    binding = proto_bytes(fixed(p["binding_id"], 16))
    instance = proto_bytes(fixed(p["instance_id"], 16))
    signature = proto_bytes(fixed(pairing["signature_hex"], 64))
    primitives = " ".join(f'primitives {{ action: "{a["action"]}" version: {a["version"]} routing_class: EXTERNAL_RUNNER }}'
                          for a in p["primitives"])
    common = f'binding_id: {binding} binding_version: {p["binding_version"]} roles: {p["roles"]} instance_id: {instance} {primitives}'
    check_record("control", "request", 2, "Hello", f'{common} pairing_proof: {signature} capabilities: {p["capabilities"]}',
                 lanes["hello_hex"])
    limits = ("max_frame_bytes: 1048576 max_attachments: 12 max_preview_bytes: 4096 max_chunk_bytes: 131072 "
              "max_active_associations: 8 max_draining_associations: 8 max_active_tool_exchanges: 16")
    welcome = (f"{common} capabilities: {p['capabilities'] & 1} owner_id: {proto_bytes(bytes([2]) * 16)} "
               f"workspace_id: {proto_bytes(bytes([3]) * 16)} runner_id: {proto_bytes(bytes([5]) * 16)} runner_incarnation: 4 "
               f"observer_id: {proto_bytes(bytes([6]) * 16)} observer_key_version: 2 limits {{ {limits} }}")
    check_record("control", "reply", 2, "Welcome", welcome, lanes["welcome_hex"])

    for expected in lanes["typed"]:
        check_record(*expected)
    for kind, opcode, message, text, expected in lanes["tool_records"]:
        child = encode_protobuf(protoc, message, text) if message else b""
        assert frame(bytes([opcode]) + child).hex() == expected, kind

    for lane, message, text, expected in lanes["updates"]:
        raw = bytes.fromhex(expected)
        child = encode_protobuf(protoc, message, text)
        assert raw == frame(b"\x80" + child)
        rejected(f"{lane} update is not a typed reply", typed_body, single_record(raw), lane, "reply")

    unknown = single_record(bytes.fromhex(lanes["unknown_durable_detail_hex"]))
    assert unknown[0] == 0x80
    decoded = decode_protobuf(protoc, "DurableEvent", unknown[1:])
    assert decoded.returncode == 0 and decoded.stdout.splitlines()[:2] == [b"sequence: 2", b"execution_id: 1"]

    for why, body, lane in [
            ("unknown opcode", b"\xff" + request_id, "rpc"),
            ("retired Unwatch opcode", b"\x10" + request_id, "rpc"),
            ("zero correlation", b"\x06" + bytes(16), "rpc"),
            ("short correlation", b"\x06" + request_id[:-1], "rpc"),
            ("Prompt on Control", b"\x06" + request_id, "control"),
            ("Ping in typed envelope", b"\x0d" + request_id, "control"),
            ("oversized Control", b"\x11" + request_id + bytes(8192 - 16), "control")]:
        rejected(why, typed_body, body, lane, "request")

    rpc = bytes.fromhex(next(row[-1] for row in lanes["typed"] if row[3] == "Prompt"))
    rejected("unclosed RPC", single_record, rpc, fin=False)
    rejected("second RPC", single_record, rpc + rpc)
    rejected("trailing partial prefix", single_record, rpc + b"\0")
    assert decode_protobuf(protoc, "Prompt", b"\x12\x02x").returncode != 0, "truncated child"


PREVIEW = struct.Struct(">BBHQQIQQHH")


def preview(raw):
    if not PREVIEW.size < len(raw) <= 1024:
        raise ValueError("invalid Preview length")
    kind, form, reserved, stream, execution, epoch, seq, as_of, call, action = PREVIEW.unpack_from(raw)
    if (kind != 3 or form != (call != 0) or reserved or not 0 < stream < (1 << 62) or stream % 4
            or not execution or not epoch or not seq or (not call and action)
            or action > 64 or PREVIEW.size + call + action >= len(raw) or b"\0" in raw[PREVIEW.size:]):
        raise ValueError("invalid Preview header or fields")
    a, b = PREVIEW.size + call, PREVIEW.size + call + action
    return stream, execution, epoch, seq, as_of, raw[PREVIEW.size:a].decode(), raw[a:b].decode(), raw[b:].decode()


def probe(body, kind, datagram):
    prefix = {"ping": b"\x01" + bytes(7), "pong": b"\x02" + bytes(7)} if datagram else {"ping": b"\x0d", "pong": b"\x0a"}
    wanted = prefix[kind]
    if len(body) != len(wanted) + 8 or not body.startswith(wanted) or not any(body[-8:]):
        raise ValueError("invalid probe")
    return int.from_bytes(body[-8:], "big")


def raw_chunk(body, limit=131_072):
    if not 6 < len(body) <= 6 + limit:
        raise ValueError("invalid chunk length")
    opcode, sequence, channel = struct.unpack_from(">BIB", body)
    if opcode != 2 or not sequence or channel not in (1, 2):
        raise ValueError("invalid chunk header")
    return sequence, channel, body[6:]


def check_fixed(lanes):
    for kind, path, nonce, expected in lanes["probes"]:
        datagram = path == "datagram"
        prefix = (1 if kind == "ping" else 2) if datagram else (13 if kind == "ping" else 10)
        body = struct.pack(">B7xQ" if datagram else ">BQ", prefix, nonce)
        assert (body if datagram else frame(body)).hex() == expected
        assert probe(body, kind, datagram) == nonce
        rejected("wrong probe direction", probe, body, "pong" if kind == "ping" else "ping", datagram)
        rejected("zero nonce", probe, body[:-8] + bytes(8), kind, datagram)
        rejected("truncated nonce", probe, body[:-1], kind, datagram)
        if datagram:
            rejected("nonzero reserved byte", probe, body[:1] + b"\1" + body[2:], kind, datagram)

    for *fields, expected in lanes["previews"]:
        stream, execution, epoch, seq, as_of, call, action, text = fields
        c, a, t = map(utf8_without_nul, (call, action, text))
        head = PREVIEW.pack(3, bool(c), 0, stream, execution, epoch, seq, as_of, len(c), len(a))
        raw = head + c + a + t
        assert raw.hex() == expected and preview(raw) == tuple(fields)
        rejected("reserved Preview byte", preview, raw[:3] + b"\1" + raw[4:])
        rejected("foreign stream direction", preview, raw[:11] + b"\x06" + raw[12:])
        rejected("zero Preview sequence", preview, raw[:24] + bytes(8) + raw[32:])
        rejected("invalid form", preview, raw[:1] + b"\2" + raw[2:])
        rejected("empty delta", preview, head + c + a)
        rejected("NUL delta", preview, head + c + a + b"\0")
        rejected("split UTF-8", preview, head + c + a + b"\xf0\x9f")
        rejected("surrogate UTF-8", preview, head + c + a + b"\xed\xa0\x80")
        at_cap = raw.ljust(1024, b"x")
        assert preview(at_cap)[-1] == text + "x" * (1024 - len(raw))
        rejected("1025-byte Preview", preview, at_cap + b"x")

    for seq, channel, data_hex, expected in lanes["chunks"]:
        data = bytes.fromhex(data_hex)
        head = struct.pack(">BIB", 2, seq, channel)
        assert frame(head + data).hex() == expected and raw_chunk(head + data) == (seq, channel, data)
        rejected("empty chunk", raw_chunk, head)
        rejected("zero sequence", raw_chunk, b"\2" + bytes(4) + bytes([channel]) + data)
        rejected("unknown channel", raw_chunk, head[:5] + b"\x03" + data)
        rejected("negotiated limit", raw_chunk, head + data, len(data) - 1)
        at_cap = bytes(131_072)
        assert raw_chunk(head + at_cap) == (seq, channel, at_cap)
        rejected("one extra tool byte", raw_chunk, head + at_cap + b"x")


def check_display(protoc):
    def serialize(display):
        # TextFormat octal escape is one input byte, not the four displayed
        # characters; the multibyte case stays UTF-8 in both input and output.
        literal = display.replace(b"\x01", b"\\001")
        text = (f"sequence: {MAX_ID} execution_id: {MAX_ID} "
                "assistant_message { epoch: 4294967295 display_text: \"").encode("ascii")
        result = subprocess.run([*protoc, "--encode=relmoor.wire.DurableEvent", "harness.proto"],
                                input=text + literal + b'" }', capture_output=True, check=True)
        assert display in result.stdout, "lost or changed protobuf display bytes"
        return len(result.stdout) + 1  # DurableEvent opcode.

    unicode_pattern = "é中🙂".encode("utf-8")
    repeats, remainder = divmod(MAX_DISPLAY, len(unicode_pattern))
    for display in (b"x" * (256 * 1024), b"\x01" * MAX_DISPLAY,
                    unicode_pattern * repeats + b"x" * remainder):
        validate_display(display)
        body_size = serialize(display)
        assert body_size <= MAX_BODY and 0 < body_size - len(display) <= 1_024, body_size
        prefix = encode_record_length(body_size)
        assert record_length(prefix, fin=True) == (body_size, 4)

    oversized = b"x" * (MAX_DISPLAY + 1)
    rejected("one additional display byte", validate_display, oversized)
    assert serialize(oversized) <= MAX_BODY, "protobuf fit alone is not display admission"
    rejected("empty final", validate_display, b"")
    rejected("NUL display", validate_display, b"a\0b")
    rejected("invalid UTF-8 display", validate_display, b"\x80")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--protoc", default=PROTOC if PROTOC.is_file() else shutil.which("protoc"),
                        help="path to the pinned protoc binary")
    args = parser.parse_args()
    if args.protoc is None:
        parser.error("protoc not found; pass --protoc")
    vectors = json.loads((WIRE / "vectors.json").read_text(encoding="utf-8"))
    assert vectors["status"] == "adopted"
    check_framing(vectors["framing"])
    check_arguments(vectors["arguments"])
    check_fixed(vectors["lanes"])
    with tempfile.TemporaryDirectory(prefix="harness-lanes-wire-") as temporary:
        directory = Path(temporary)
        check_proofs(directory, vectors)
        protoc = check_protobuf(directory, vectors["protobuf"], args.protoc)
        check_display(protoc)
        check_typed(protoc, vectors["lanes"], vectors["pairing"])
    print("HARNESS-LANES schema, proof, framing, typed lanes, fixed-body, argument and display vectors passed; no runtime exercised.")


if __name__ == "__main__":
    main()
