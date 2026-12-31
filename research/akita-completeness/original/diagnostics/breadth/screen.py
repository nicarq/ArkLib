import csv
import re
import subprocess
import sys
from pathlib import Path

_ROOT = Path(__file__).resolve().parent
_FIELDS = ('id','method','information','screen','result','remaining')


def _run(letter):
    program = _ROOT / (letter+'.py')
    out = subprocess.run([sys.executable,'-B',program],cwd=_ROOT,
                         capture_output=True,text=True,check=True)
    if out.stderr:
        print(out.stderr,file=sys.stderr)
    rows = list(csv.reader(out.stdout.splitlines(),delimiter='\t',quoting=csv.QUOTE_NONE))
    assert rows and (_ROOT/(letter+'.md')).exists()
    assert len({r[1].casefold() for r in rows}) == len(rows)
    for i,row in enumerate(rows,1):
        assert len(row)==6 and row[0] == f'{letter}{i:02d}',row
        assert row[3] in {'bound','exact','refuted','diagnostic'}
    return rows


def _report(letters):
    assert re.fullmatch('[a-z]+',letters)
    rows = [row for letter in letters for row in _run(letter)]
    assert len({r[0] for r in rows}) == len(rows)
    return '\n'.join('\t'.join(row) for row in [_FIELDS,*rows])+'\n'


if __name__ == '__main__':
    sys.stdout.write(_report(sys.argv[1] if len(sys.argv)>1 else 'abcdefghij'))
