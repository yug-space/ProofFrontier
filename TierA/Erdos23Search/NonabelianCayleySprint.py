"""Exhaust inverse-closed triangle-free connection sets for explicit nonabelian groups."""
import argparse
from itertools import permutations, product
from random import Random


def matrix_group(special):
    elements = [x for x in product(range(3), repeat=4)
                if (x[0]*x[3]-x[1]*x[2]) % 3 in ((1,) if special else (1, 2))]
    def mul(x, y):
        a,b,c,d = x
        e,f,g,h = y
        return ((a*e+b*g)%3,(a*f+b*h)%3,(c*e+d*g)%3,(c*f+d*h)%3)
    return elements, mul, (1,0,0,1)


def perm_product(degree, cyclic, alternating=False):
    elements = [(p, k) for p in permutations(range(degree)) for k in range(cyclic)
                if not alternating or sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2 == 0]
    def mul(x,y):
        p,i=x
        q,j=y
        return tuple(p[a] for a in q),(i+j)%cyclic
    return elements,mul,(tuple(range(degree)),0)


def dicyclic(n):
    return list(product(range(2*n),range(2))), (
        lambda x,y: ((x[0]+(-1 if x[1] else 1)*y[0]+n*x[1]*y[1])%(2*n), x[1]^y[1])
    ),(0,0)


def group_table(data):
    elements, mul, e = data
    elements = [e]+[x for x in elements if x!=e]
    ix={x:i for i,x in enumerate(elements)}
    table = [[ix[mul(x,y)] for y in elements] for x in elements]
    n=len(table)
    assert table[0]==list(range(n)) and all(len(set(row))==n and row[0]==i for i,row in enumerate(table))
    assert all(table[table[a][b]][c]==table[a][table[b][c]]
               for a in range(n) for b in range(n) for c in range(n))
    return table


def maximal_masks(table):
    n=len(table)
    orbit=[]
    label={}
    for i in range(1,n):
        if i not in label:
            orb=sorted({i,table[i].index(0)})
            for x in orb:
                label[x]=len(orbit)
            orbit.append(orb)
    forbidden=set()
    for i in range(1,n):
        for j in range(1,n):
            k=table[i][j]
            if k:
                forbidden.add((1<<label[i])|(1<<label[j])|(1<<label[k]))
    constraints=[[] for _ in orbit]
    for f in forbidden:
        if any(g!=f and g&f==g for g in forbidden):continue
        i=f.bit_length()-1
        constraints[i].append(f^(1<<i))
    legal=[0]
    for i, blockers in enumerate(constraints):
        legal.extend([m|(1<<i) for m in legal if not any(m&b==b for b in blockers)])
    maximal=set(legal)
    for m in legal:
        bits=m
        while bits:
            k=bits&-bits
            maximal.discard(m^k)
            bits-=k
    return orbit,sorted(maximal),len(legal)


def graph(table, conn):
    adj=[sum(1<<row[s] for s in conn) for row in table]
    assert all((adj[j]>>i)&1 and not (adj[j]&a) for i,a in enumerate(adj)
               for j in range(len(adj)) if (a>>j)&1)
    return adj


def cut_loss(adj, mask):
    return sum((a&(mask if mask>>i&1 else ~mask)).bit_count() for i,a in enumerate(adj))//2


def heuristic(adj, seed):
    n=len(adj)
    k=adj[0].bit_count()
    rng=Random(seed)
    best=n*k//2+1
    witness=0
    seeds=[0]+adj+[rng.getrandbits(n) for _ in range(16)]
    for mask in seeds:
        while True:
            moves=[(2*(a&(mask if mask>>i&1 else ~mask)).bit_count()-k,i) for i,a in enumerate(adj)]
            gain=max(s for s,_ in moves)
            if gain<=0:break
            mask^=1<<rng.choice([i for s,i in moves if s==gain])
        score=cut_loss(adj,mask)
        if score < best:
            best,witness=score,mask
        if 25*best<=n*n:break
    return best,witness


def exact(adj, initial):
    n=len(adj)
    best, witness=initial
    def visit(a,b,free,fixed):
        nonlocal best,witness
        if not free:
            if fixed<best:best,witness=fixed,a
            return
        least=fixed
        branch=(-1,-1,-1)
        todo=free
        while todo:
            bit=todo&-todo
            todo-=bit
            i=bit.bit_length()-1
            x=(a&adj[i]).bit_count()
            y=(b&adj[i]).bit_count()
            least+=min(x,y)
            if least>=best:return
            key=(abs(x-y),x+y,i)
            if key>branch:branch=key
        i=branch[2]
        bit=1<<i
        x=(a&adj[i]).bit_count()
        y=(b&adj[i]).bit_count()
        options=[(fixed+x,a|bit,b),(fixed+y,a,b|bit)]
        for cost,aa,bb in sorted(options):
            if cost<best:visit(aa,bb,free^bit,cost)
    visit(1,0,(1<<n)-2,0)
    assert cut_loss(adj,witness)==best
    return best,witness


def quarter_cover(table, generators, initial, seed):
    """Certify per-edge loss at most one fourth by equal-weight translated cuts."""
    n=len(table)
    rng=Random(seed)
    # Right-generator orbits give edge classes under all left translations.
    gs=[s for s in generators if s<=table[s].index(0)]
    image=[[r[s] for r in table] for s in gs]
    pairs=[[(i,j) for i,j in enumerate(col) if i<j or table[s][s]!=0]
           for s,col in zip(gs,image)]
    cumulative=[0]*len(gs)
    masks=[]
    for step in range(28):
        if step==0:
            mask=initial
        else:
            prices=[4+max(0,4*m-n*step)**2 for m in cumulative]
            best=None
            for _ in range(2):
                mask=rng.getrandbits(n)
                gain=[0]*n
                links=[[] for _ in range(n)]
                for ps,price,s in zip(pairs,prices,gs):
                    price*=2 if table[s][s]==0 else 1
                    for i,j in ps:
                        links[i].append((j,price))
                        links[j].append((i,price))
                        sign=1 if ((mask>>i^mask>>j)&1)==0 else -1
                        gain[i]+=sign*price
                        gain[j]+=sign*price
                while max(gain)>0:
                    v=max(range(n),key=gain.__getitem__)
                    for j,price in links[v]:
                        gain[j]+=(-2 if ((mask>>v^mask>>j)&1)==0 else 2)*price
                    gain[v]=-gain[v]
                    mask^=1<<v
                cost=sum(p*sum(((mask>>i^mask>>j)&1)==0 for i,j in enumerate(col))
                         for p,col in zip(prices,image))
                if best is None or cost<best[0]:best=(cost,mask)
            mask=best[1]
        masks.append(mask)
        for z,col in enumerate(image):
            cumulative[z]+=sum(((mask>>i^mask>>j)&1)==0 for i,j in enumerate(col))
        if all(4*m<=n*len(masks) for m in cumulative):
            # Independent check using every generator, including inverse partners.
            assert all(4*sum(((c>>i^c>>row[s])&1)==0 for c in masks
                             for i,row in enumerate(table)) <= n*len(masks) for s in generators)
            return len(masks)
    return 0


def weighted_challenge(adj,mask,seed):
    """Three arbitrary positive integral loadings; return checked cut certificates."""
    n=len(adj)
    rng=Random(seed)
    edges=[(i,j) for i in range(n) for j in range(i) if adj[i]>>j&1]
    result=[0,0,0]
    for loading in range(3):
        w=[rng.choice((1,1,2,3,5,8,13)) if loading==0 else
           (7 if rng.randrange(3)==0 else 1) if loading==1 else rng.randint(1,11)
           for _ in range(n)]
        target=sum(w)**2
        weighted=[(i,j,w[i]*w[j]) for i,j in edges]
        edge_mass=sum(m for _,_,m in weighted)
        result[1]+=2486*target<20000*edge_mass<3197*target
        for attempt in range(6):
            c=mask if attempt==0 else rng.getrandbits(n)
            while True:
                loss=0
                gains=[0]*n
                for i,j,mass in weighted:
                    same=((c>>i^c>>j)&1)==0
                    loss+=mass if same else 0
                    step=mass if same else -mass
                    gains[i]+=step
                    gains[j]+=step
                if 25*loss<=target or max(gains)<=0:break
                c^=1<<max(range(n),key=gains.__getitem__)
            if 25*loss<=target:
                assert 25*sum(w[i]*w[j] for i,j in edges if ((c>>i^c>>j)&1)==0)<=target
                result[0]+=1
                break
        else:
            result[2]+=1
    return result


def run(name,data,exact_peak,quarter,exact_all,weighted):
    tab=group_table(data); n=len(tab)
    orbits,maximal,total=maximal_masks(tab)
    worst=(-1,)
    hard=0
    band=0
    covered=0
    cover_size=0
    maximum_minimum=0
    weighted_totals=[0,0,0]
    for m in maximal:
        conn=[s for i,orb in enumerate(orbits) if m>>i&1 for s in orb]
        adj=graph(tab,conn)
        band+=2486*n<10000*len(conn)<3197*n
        score,mask=heuristic(adj,m)
        if 25*score>n*n:
            hard+=1
            score,mask=exact(adj,(score,mask))
        assert cut_loss(adj,mask)==score
        if 25*score>n*n:raise AssertionError(("COUNTEREXAMPLE",name,m,conn,score,mask))
        if exact_all:
            score,mask=exact(adj,(score,mask))
            maximum_minimum=max(maximum_minimum,score)
        if quarter:
            count=quarter_cover(tab,conn,mask,m)
            covered+=count>0
            cover_size=max(cover_size,count)
        if weighted:
            r=weighted_challenge(adj,mask,m+541)
            weighted_totals=[a+b for a,b in zip(weighted_totals,r)]
        if score>worst[0]:worst=(score,m,mask,conn)
    print(f"{name}: order={n} connection_sets={total} maximal={len(maximal)} "
          f"middle_maximal={band} allowance={n*n//25} largest_certificate={worst[0]} "
          f"exact_fallbacks={hard}",flush=True)
    if weighted:
        print(f"  unequal integral weights: certified={weighted_totals[0]}, "
              f"middle={weighted_totals[1]}, unresolved={weighted_totals[2]}", flush=True)
    if exact_all:
        print(f"  sharp maximum of unrestricted minima across this group={maximum_minimum}",
              flush=True)
    if quarter:
        print(f"  exact quarter covers={covered}/{len(maximal)}; largest support before "
              f"translation={cover_size}",flush=True)
    if exact_peak and n<=32:
        score,m,mask,conn=worst
        best,witness=exact(graph(tab,conn),(score,mask))
        print(f"  exact replay on largest-certificate example: orbit_mask={m} "
              f"uniform_minimum={best} cut={witness}",flush=True)


def self_check():
    # Direct subset and cut enumeration, independent of forbidden-orbit pruning
    # and of the cut branch and bound.
    tab=group_table(perm_product(3,1))
    orb,maximal,total=maximal_masks(tab)
    legitimate=set()
    for m in range(1<<len(orb)):
        conn={s for i,o in enumerate(orb) if m>>i&1 for s in o}
        if all(tab[x][y] not in conn for x in conn for y in conn):
            legitimate.add(m)
    assert len(legitimate)==total
    assert set(maximal)=={m for m in legitimate if not any(
        m!=k and m&k==m for k in legitimate)}
    for m in maximal:
        conn=[s for i,o in enumerate(orb) if m>>i&1 for s in o]
        adj=graph(tab,conn)
        assert exact(adj,heuristic(adj,m))[0]==min(cut_loss(adj,c) for c in range(1<<6))


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled")
    self_check()
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exact-example',action='store_true')
    parser.add_argument('--group',action='append')
    parser.add_argument('--quarter',action='store_true')
    parser.add_argument('--exact-all',action='store_true')
    parser.add_argument('--weighted',action='store_true')
    args=parser.parse_args()
    families={'S4':perm_product(4,1), 'A4xC2':perm_product(4,2,True),
              'S3xC4':perm_product(3,4), 'Dic6':dicyclic(6),
              'SL2F3':matrix_group(True), 'Dic7':dicyclic(7), 'Dic8':dicyclic(8),
              'A4xC3':perm_product(4,3,True), 'Dic9':dicyclic(9), 'GL2F3':matrix_group(False)}
    for name in args.group or families:run(name,families[name],args.exact_example,args.quarter,args.exact_all,args.weighted)
