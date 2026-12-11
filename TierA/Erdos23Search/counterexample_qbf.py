"""Write a quantified CNF whose models are triangle-free counterexamples."""
import argparse
from itertools import combinations
from pathlib import Path


class Formula:
    def __init__(self):
        self.variables = 0
        self.clauses = []

    def variable(self):
        self.variables += 1
        return self.variables

    def conjunction(self, a, b):
        v = self.variable()
        self.clauses.extend([(-v, a), (-v, b), (v, -a, -b)])
        return v

    def xor(self, a, b):
        v = self.variable()
        self.clauses.extend([(a,b,-v), (-a,-b,-v), (a,-b,v), (-a,b,v)])
        return v

    def majority(self, a, b, c):
        v = self.variable()
        for x,y in combinations((a,b,c),2):
            self.clauses.extend([(-x,-y,v), (x,y,-v)])
        return v

    def at_least(self, literals, threshold, zero):
        # Each column holds literals of equal binary significance. Three inputs
        # become their one-bit parity and a majority carry to the next column.
        cols = [list(literals)]
        bits = []
        i = 0
        while i < len(cols):
            col = cols[i]
            carries = []
            while len(col) >= 3:
                a,b,c = col.pop(),col.pop(),col.pop()
                col.append(self.xor(self.xor(a,b),c))
                carries.append(self.majority(a,b,c))
            if len(col) == 2:
                a,b = col
                bits.append(self.xor(a,b))
                carries.append(self.conjunction(a,b))
            else:
                bits.append(col[0] if col else zero)
            if carries:
                cols.append(carries)
            i += 1
        if threshold >= (1 << len(bits)):
            self.clauses.append(())
            return
        ge = -zero
        for i,b in enumerate(bits):
            if (threshold>>i)&1:
                ge = self.conjunction(b,ge)
            else:
                ge = -self.conjunction(-b,-ge)
        self.clauses.append((ge,))


def write_problem(n, threshold, path):
    f = Formula()
    edges = {e:f.variable() for e in combinations(range(n),2)}
    # Pin vertex 0 in the first class. Each bipartition occurs exactly once.
    colours = [None] + [f.variable() for _ in range(n-1)]
    first_aux = f.variables + 1
    zero = f.variable()
    f.clauses.append((-zero,))
    colours[0] = zero
    for i,j,k in combinations(range(n),3):
        f.clauses.append((-edges[i,j],-edges[i,k],-edges[j,k]))
    mono = [f.conjunction(edge, -f.xor(colours[i],colours[j])) for (i,j),edge in edges.items()]
    f.at_least(mono, threshold, zero)

    with Path(path).open('w') as out:
        print('p cnf',f.variables,len(f.clauses),file=out)
        print('e',*edges.values(),0,file=out)
        print('a',*colours[1:],0,file=out)
        print('e',*range(first_aux,f.variables+1),0,file=out)
        for clause in f.clauses:
            print(*clause,0,file=out)
    print(n,threshold,f.variables,len(f.clauses))


if __name__ == '__main__':
    p = argparse.ArgumentParser(__doc__)
    p.add_argument('n',type=int)
    p.add_argument('threshold',type=int)
    p.add_argument('outfile')
    args=p.parse_args()
    if args.n<2 or args.threshold<0: p.error('n must be at least 2 and threshold nonnegative')
    write_problem(args.n,args.threshold,args.outfile)
