#!/usr/bin/env python3
"""Resolve fixture allocation traces while their exact ELF objects still exist."""

import argparse
import collections
import json
import os
import re
import subprocess
import sys


class Symbolizer:
    def __init__(self, fallbacks):
        self.fallbacks = fallbacks
        self.objects = {}
        self.paths = collections.defaultdict(lambda: {"captured": set(), "verified": set()})
        self.frames = {}

    def register(self, build_id, path):
        self.paths[build_id]["captured"].add(path)
        for candidate in [path, *self.fallbacks]:
            try:
                fd = os.open(candidate, os.O_RDONLY | os.O_CLOEXEC)
                try:
                    notes = subprocess.check_output(
                        ["readelf", "-n", f"/proc/self/fd/{fd}"],
                        pass_fds=(fd,), text=True, stderr=subprocess.PIPE,
                    )
                    ids = re.findall(r"Build ID:\s*([0-9a-fA-F]+)", notes)
                    if len(ids) != 1 or ids[0].lower() != build_id:
                        os.close(fd)
                        continue
                except BaseException:
                    os.close(fd)
                    raise
            except (OSError, subprocess.CalledProcessError):
                continue
            self.paths[build_id]["verified"].add(candidate)
            if build_id in self.objects:
                os.close(fd)
            else:
                self.objects[build_id] = fd
            return
        raise ValueError(f"no object matches build ID {build_id} for {path}")

    def resolve(self, frame):
        if frame is None:
            return {"unresolved": True}
        build_id, offset = frame
        if frame not in self.frames:
            fd = self.objects[build_id]
            result = subprocess.check_output(
                ["addr2line", "-f", "-C", "-e", f"/proc/self/fd/{fd}", "0x" + offset],
                pass_fds=(fd,), text=True, stderr=subprocess.PIPE,
            ).splitlines()
            if len(result) != 2:
                raise ValueError(f"unexpected addr2line output for {build_id}: {result!r}")
            self.frames[frame] = (result[0], result[1])
        function, location = self.frames[frame]
        return {"build_id": build_id, "offset": offset,
                "function": function, "location": location}

    def close(self):
        for fd in self.objects.values():
            os.close(fd)


def read_trace(path, symbolizer, totals, windows):
    match = re.fullmatch(r"alloc-(\d+)-(\d+)\.trace", os.path.basename(path))
    if not match:
        raise ValueError(f"unexpected trace filename: {path}")
    pid, tid = map(int, match.groups())
    modules = {}
    with open(path, encoding="ascii") as source:
        if source.readline() != "RELMOOR_ALLOC_STACKS_2\n":
            raise ValueError(f"invalid trace header: {path}")
        active = []
        for line in source:
            fields = line.split()
            if not fields:
                raise ValueError(f"empty record in {path}")
            if fields[0] == "M" and len(fields) == 5 and active:
                index = int(fields[1])
                int(fields[2], 16)  # Mapping base is provenance, not an aggregation key.
                build_id = fields[3]
                if index in modules or not re.fullmatch(r"[0-9a-f]+", build_id):
                    raise ValueError(f"invalid module definition in {path}")
                object_path = os.fsdecode(bytes.fromhex(fields[4]))
                symbolizer.register(build_id, object_path)
                modules[index] = build_id
            elif fields[0] == "B" and len(fields) == 2:
                active.append([fields[1], 0, 0])
            elif fields[0] == "E" and len(fields) == 3:
                if not active:
                    raise ValueError(f"unmatched window end in {path}")
                cut, calls, size = active.pop()
                if (calls, size) != (int(fields[1]), int(fields[2])):
                    raise ValueError(f"allocation totals do not reconcile in {path}: {cut}")
                windows.append({"pid": pid, "tid": tid, "cut": cut,
                                "calls": calls, "bytes": size})
            elif fields[0] == "A" and len(fields) >= 2 and active:
                size = int(fields[1])
                if size < 0 or len(fields) > 32:
                    raise ValueError(f"invalid allocation record in {path}")
                frames = []
                for token in fields[2:]:
                    if token == "U":
                        frames.append(None)
                    else:
                        index, offset = token.split(":")
                        index = int(index)
                        int(offset, 16)
                        if index not in modules:
                            raise ValueError(f"undefined module in {path}")
                        frames.append((modules[index], offset))
                stack = tuple(frames)
                for window in active:
                    window[1] += 1
                    window[2] += size
                    item = totals[(window[0], stack)]
                    item[0] += 1
                    item[1] += size
            else:
                raise ValueError(f"invalid trace record in {path}: {line!r}")
        if active:
            raise ValueError(f"unfinished allocation window in {path}")


def check_counts(path, windows, selected_pids):
    expected = collections.Counter((w["pid"], w["cut"], w["calls"], w["bytes"]) for w in windows)
    observed = collections.Counter()
    with open(path, encoding="ascii") as source:
        for line in source:
            pid, cut, calls, size, _cpu = line.rstrip("\n").split("\t")
            if not selected_pids or int(pid) in selected_pids:
                observed[(int(pid), cut, int(calls), int(size))] += 1
    if selected_pids and ({key[0] for key in observed} != selected_pids or
                          {key[0] for key in expected} != selected_pids):
        raise ValueError("selected worker PIDs must each have both counter windows and stack windows")
    if expected != observed:
        raise ValueError(f"whole-turn counter mismatch: stack-only={expected - observed}; counter-only={observed - expected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counts", help="existing RELMOOR_FIXTURE_ALLOC_TRACE file to reconcile")
    parser.add_argument("--pid", type=int, action="append", default=[],
                        help="expected worker PID (repeat); default is every PID in --counts")
    parser.add_argument("--object", action="append", default=[],
                        help="fallback ELF object, matched by build ID (repeatable)")
    parser.add_argument("--output", required=True, help="private JSON output path")
    parser.add_argument("traces", nargs="+", help="alloc-PID-TID.trace files")
    args = parser.parse_args()
    totals = collections.defaultdict(lambda: [0, 0])
    windows = []
    symbolizer = Symbolizer(args.object)
    try:
        for path in args.traces:
            read_trace(path, symbolizer, totals, windows)
        if args.counts:
            check_counts(args.counts, windows, set(args.pid))
        elif args.pid:
            raise ValueError("--pid requires --counts")
        stacks = [{"cut": cut, "calls": values[0], "bytes": values[1],
                   "frames": [symbolizer.resolve(frame) for frame in stack]}
                  for (cut, stack), values in totals.items()]
        stacks.sort(key=lambda item: (-item["bytes"], -item["calls"]))
        fd = os.open(args.output, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as output:
            provenance = {build_id: {kind: sorted(paths) for kind, paths in entry.items()}
                          for build_id, entry in symbolizer.paths.items()}
            json.dump({"windows": windows, "objects": provenance, "stacks": stacks}, output, indent=2)
            output.write("\n")
    finally:
        symbolizer.close()


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"allocation_stacks: {error}", file=sys.stderr)
        sys.exit(1)
