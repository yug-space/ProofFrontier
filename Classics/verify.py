"""Replay the Lean lemmas. Optional checks refresh external status and rerun lattice search."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
LAKE = HERE.parent / 'TierA' / 'LeafBridge'
DECLS = ['erdos203_box', 'erdos686_nonsquare', 'four_implies_two', 'four_exclusion', 'six_exclusion', 'erdos203_diagonals', 'erdos773_interval']


def run(*cmd, env=None):
    return subprocess.check_output(cmd, text=True, cwd=LAKE, env=env).strip()


def replay():
    files = [HERE / name for name in ('Partial.lean', 'Six.lean', 'Diagonals.lean', 'Squares.lean')]
    sources = [file.read_text() for file in files]
    imports = sorted({s for src in sources for s in src.splitlines() if s.startswith('import ')})
    body = '\n'.join(s for src in sources for s in src.splitlines() if not s.startswith('import '))
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', body):
        raise ValueError('Unexpected proof escape')
    with tempfile.TemporaryDirectory() as tmp:
        name = 'ClassicLemmas'
        path = Path(tmp) / (name+'.lean')
        path.write_text('\n'.join(imports)+'\n'+body)
        env = dict(os.environ, LEAN_PATH=tmp+os.pathsep+run('lake','env','printenv','LEAN_PATH'))
        log = run('lean','-DwarningAsError=true','-R',tmp,'-o',str(path.with_suffix('.olean')),
                  str(path),env=env)
        print(log, flush=True)
        for decl in DECLS:
            m = re.search(rf"^'ProofFrontier\.{decl}' depends on axioms: \[([^\]]+)\]",log,re.M)
            if not m or set(m[1].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
                raise ValueError(decl)
        check = run('leanchecker','--verbose',name,env=env)
        if name not in check:
            raise ValueError(check)
        print(check)
        receipt = dict(lean=run('lean','--version'), kernel_replay=check, axiom_log=log.splitlines(),
                       sha256={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in files})
        (HERE/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')


def fetch(url):
    with urllib.request.urlopen(url, timeout=30) as response:
        return response.read().decode()


def check_targets(live):
    rows = json.loads((HERE/'targets.json').read_text())['targets']
    if len(rows) != 22 or len({row['id'] for row in rows}) != 22:
        raise ValueError('Expected 22 distinct targets')
    if live:
        url = 'https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml'
        records = dict(re.findall(r'- number: "(\d+)"(.*?)(?=\n- number: |\Z)',fetch(url),re.S))
    for row in rows:
        n = row['number']
        if (row['year'] > 1996 or row['left_to_solve'] != 'open' or row['erdos_status'] != 'open'
                or row['solution'] is not None or row['proof_claims_listed']):
            raise ValueError(n)
        if live:
            rec = records[str(n)]
            api = json.loads(fetch('https://lefttosolve.com/api/problems/'+row['id']))
            if (not re.search(r'informal_status:\s+state: "open"',rec)
                    or re.search(r'proof_claims: [1-9]',rec) or api['kind'] != 'open'
                    or api['erdosState'] != 'open' or api['solution'] is not None
                    or api['lean'] != row['lean'] or api.get('pending')):
                raise ValueError(f'Review changed status or target for #{n}')
    print('Checked',len(rows),'targets against', 'live records' if live else 'saved records',flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--live',action='store_true')
    parser.add_argument('--search',action='store_true')
    parser.add_argument('--skip-lean',action='store_true')
    args = parser.parse_args()
    check_targets(args.live)
    if not args.skip_lean:
        replay()
    if args.search:
        import lattice
        if lattice.run(128) != json.loads((HERE/'lattice.json').read_text()):
            raise ValueError('Search did not reproduce')
        print('Lattice search reproduced')
