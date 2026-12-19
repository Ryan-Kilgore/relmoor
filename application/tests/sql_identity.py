from pathlib import Path
import runpy

assembler = runpy.run_path(str(Path(__file__).resolve().parents[2] / 'extension/sql/assemble.py'))
identity = assembler['normalize_sig']
if __name__ == "__main__":
    assert identity('harness.sample(IN old integer, OUT value text)') == identity('harness.sample(renamed pg_catalog.int4)')
    assert identity('harness.sample(double precision, varchar[])') == identity('harness.sample(x float8, values character varying[])')
    assert identity('harness.sample(INOUT n bigint)') != identity('harness.sample(n int4)')
    assert identity('harness.sample(x public.event)') != identity('harness.sample(x other.event)')
    print('PASS: SQL identity ignores argument names and distinguishes input-type overloads')

CASES = (
    "n numeric(12, 3) DEFAULT round(12.345::numeric, 2), label varchar(30) DEFAULT 'a,b)'",
    'IN "arg,one" integer, INOUT x character varying(8)[], OUT label text',
    "at_time timestamp(3) with time zone, names text[] DEFAULT ARRAY['a,b', ')']",
    "name text DEFAULT $$a,b)$$, price decimal(10,2) DEFAULT coalesce(NULL, 1.25)",
)


def check_catalog(f):
    for args in CASES:
        declaration = f"CREATE FUNCTION pg_temp.signature({args})"
        expected = next(assembler['declarations'](declaration))[2]
        ddl = declaration + (" RETURNS record" if "OUT label" in args else " RETURNS void")
        # Creating and inspecting the declaration on one connection resolves
        # aliases, ignores output arguments, and discards typmods exactly as PG does.
        actual = f.psql("BEGIN; " + ddl + """ LANGUAGE plpgsql AS $$BEGIN RETURN; END$$;
            SELECT 'pg_temp.signature(' || string_agg(
                CASE WHEN t.typelem <> 0 THEN e.typname || '[]' ELSE t.typname END, ',' ORDER BY a.ord) || ')'
            FROM pg_proc p CROSS JOIN LATERAL unnest(p.proargtypes) WITH ORDINALITY a(id,ord)
            JOIN pg_type t ON t.oid=a.id LEFT JOIN pg_type e ON e.oid=t.typelem
            WHERE p.pronamespace=pg_my_temp_schema() AND p.proname='signature'; ROLLBACK;""")
        assert actual == expected, (args, actual, expected)
    print('PASS: extracted overload identities match PostgreSQL pg_proc.proargtypes')
