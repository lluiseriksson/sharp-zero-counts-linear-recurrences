"""Rebuild the four checks locally. Use --write to refresh the paper and audit extract."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PAPER = ROOT / 'paper'
ENV = {**os.environ, 'SOURCE_DATE_EPOCH': '1797465600', 'FORCE_SOURCE_DATE': '1',
       'PYTHONDONTWRITEBYTECODE': '1'}


def require(test, reason):
    if not test:
        raise RuntimeError(reason)


def run(*cmd, cwd=ROOT):
    proc = subprocess.run(cmd, cwd=cwd, env=ENV, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        print(proc.stdout)
        proc.check_returncode()
    return proc.stdout


def compare(path, data, write):
    if write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data, 'rebuild differs from '+path.name)


def lean_check(write):
    require((LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0', 'version')
    forbidden = r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|partial|csimp|grind)\b'
    for f in LEAN.glob('*.lean'):
        src = f.read_text()
        require(not re.search(forbidden, src), 'forbidden token in '+f.name)
        require(set(re.findall(r'^import (.+)$', src, re.M)) <= {'Init','Recurrences','Families'}, 'imports')
    run('lake', 'clean', cwd=LEAN)
    out = run('lake', 'build', '--wfail', cwd=LEAN)
    require('warning:' not in out.lower(), 'Lean diagnostics')
    lines = [line.split(': ', 2)[-1] for line in out.splitlines()
             if 'depends on axioms:' in line or 'does not depend on any axioms' in line]
    names = re.findall(r'^#print axioms (.+)$', (LEAN / 'AuditAxioms.lean').read_text(), re.M)
    require(len(names) == len(lines) == 29, 'missing Lean audit lines')
    for line, name in zip(lines, names):
        require(line.startswith("'"+name+"' "), 'unexpected theorem '+line)
        if 'depends on axioms:' in line:
            deps = set(line.split('[')[1].split(']')[0].split(', '))
            require(deps <= {'propext', 'Quot.sound', 'Classical.choice'}, 'dependency '+line)
    compare(LEAN / 'audit.txt', ('\n'.join(lines)+'\n').encode(), write)
    print('Lean 4.36.0 clean build passed for',len(lines),'audited theorems', flush=True)


def paper_check(write):
    with tempfile.TemporaryDirectory() as work:
        src = PAPER / 'main.tex'
        shutil.copyfile(src, Path(work) / 'main.tex')
        for _ in range(3):
            run('pdflatex','-interaction=nonstopmode','-halt-on-error','main.tex',cwd=work)
        log = (Path(work) / 'main.log').read_text()
        require(not re.search(r'warning|overfull|underfull',log,re.I), 'TeX diagnostics')
        meta = run('pdfinfo','main.pdf',cwd=work)
        require(re.search(r'^Author:\s+Lluis Eriksson$',meta,re.M), 'PDF author')
        pages = int(re.search(r'Pages:\s+(\d+)',meta)[1])
        require(12 <= pages <= 18 and '(A4)' in meta, 'PDF size')
        body = run('pdftotext','-layout','main.pdf','-',cwd=work)
        for text in (src.read_text(),body):
            require(not any(s in text for s in ('–','—','--','~','/srv/','??')), 'text hygiene')
            require(text.count('Scope Boundary Ledger') == 1, 'scope')
        require(src.read_text().count(r'\bibitem{') == 23, 'references')
        compare(PAPER / 'main.pdf',(Path(work) / 'main.pdf').read_bytes(),write)
        print('Three passes completed,',pages,'A4 pages, clean final log', flush=True)


if __name__ == '__main__':
    require(sys.argv[1:] in ([],['--write']), 'usage: review.py [--write]')
    write = '--write' in sys.argv
    print(run(sys.executable,'scripts/verify_zero_float.py','--check').strip(), flush=True)
    tests = run('pytest','-v','-W','error')
    require('passed' in tests, 'tests')
    print(tests.splitlines()[-1], flush=True)
    lean_check(write)
    paper_check(write)
