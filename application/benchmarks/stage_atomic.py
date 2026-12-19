"""Verify the fixture trace ABI with concurrent writers in separate processes."""
import ctypes
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).parent))
from fixture_provider_stage_trace import init, load

with tempfile.TemporaryDirectory() as tmp:
    directory = Path(tmp)
    library = directory / 'mark.so'
    src = Path(__file__).parent
    subprocess.run(['c++', '-std=c++23', '-O2', '-shared', '-fPIC',
                    '-I', src, src / 'stages.cpp', '-x', 'c++', '-', '-o', library], check=True,
                   input='''#include "stages.hpp"
extern "C" void mark(unsigned key) {
    using namespace harness::fixture_stage;
    record(provider_parse, {1,2,key,1,0,1,1,0,0,0,0});
}''', text=True)
    path = directory / 'rows'
    init(path)
    os.environ.update(RELMOOR_FIXTURE_STAGE_TRACE=str(path), RELMOOR_PROVIDER_TEST_BASE_URL='http://127.0.0.1:1')
    mark = ctypes.CDLL(str(library)).mark
    mark.argtypes = [ctypes.c_uint]
    mark.restype = None
    children = []
    for writer in range(4):
        pid = os.fork()
        if not pid:
            for n in range(4096):
                mark(writer * 4096 + n + 1)
            os._exit(0)
        children.append(pid)
    for child in children:
        assert os.waitpid(child, 0) == (child, 0)
    rows, count, overflow, unpublished = load(path)
    assert count == 16384 and not overflow and not unpublished
    assert {row.pid for row in rows} == set(children)
    assert sorted(row.execution for row in rows) == list(range(1, count + 1))
    print('PASS: four processes published 16384 distinct trace rows')
