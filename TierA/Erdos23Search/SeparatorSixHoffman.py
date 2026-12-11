"""Exact graph and matrix certificate for the six-anchor relative-cut obstruction."""
import numpy as np


def verify():
    h = np.zeros((50, 50), dtype=np.int64)

    def join(matrix, u, v):
        matrix[u, v] = matrix[v, u] = 1

    for a in range(5):
        for j in range(5):
            join(h, 5*a+j, 5*a+(j+1)%5)
            join(h, 25+5*a+j, 25+5*a+(j+2)%5)
            for b in range(5):
                join(h, 5*a+j, 25+5*b+(a*b+j)%5)
    ident = np.eye(50, dtype=np.int64)
    all_ones = np.ones((50, 50), dtype=np.int64)
    assert (h.sum(axis=0) == 7).all()
    assert np.array_equal(h@h, 6*ident-h+all_ones)
    assert not h.diagonal().any()
    product = np.kron(np.ones((3, 3),dtype=np.int64)-np.eye(3,dtype=np.int64),h)
    assert product.sum() == 2100

    graph = np.zeros((158,158),dtype=np.int64)
    graph[:150,:150] = product
    root = [156,157]
    join(graph,*root)
    for a in range(3):
        for side in range(2):
            q = 150+2*a+side
            join(graph,q,root[side])
            for i in range(50):
                join(graph,q,50*a+i)
        for b in range(3):
            if a != b:
                join(graph,150+2*a,150+2*b+1)
    walks = graph@graph
    assert not graph.diagonal().any()
    assert ((walks*graph) == 0).all()
    assert np.all(graph+walks > 0)
    assert not graph[:150,156:].any() and graph[156,157] == 1
    assert graph[:150,150:156].sum(axis=1).min() == 2
    assert graph[150:156,150:156].sum() == 6*2
    assert not graph[150:156:2,150:156:2].any()
    assert not graph[151:156:2,151:156:2].any()
    assert all((graph[150:156,v].sum() >= 2) for v in list(range(150))+root)
    multiplicity = np.array([20]*150+[1]*6+[2]*2, dtype=np.int64)
    assert multiplicity.sum() == 3010
    assert multiplicity @ graph @ multiplicity == 852044
    assert int(267*20**2)*4 > int(multiplicity @ graph @ multiplicity)//2
    colors = np.array([0]*100+[1]*50+[1,1,1,1,0,0,0,1])
    same_color_edges = graph * (colors[:,None] == colors[None,:])
    assert multiplicity @ same_color_edges @ multiplicity == 280016
    assert 140008 < (3010//5)**2
    # Move both extra root twins to vertex zero, so the far shore is exactly an edge.
    single = np.array([22]+[20]*149+[1]*8, dtype=np.int64)
    assert single.sum() == 3010 and single[150:156].sum() == 6 and single[156:].sum() == 2
    assert single @ graph @ single == 853154
    single_cut = int(single @ same_color_edges @ single)//2
    assert 426577 < 4*106800 and single_cut < (3010//5)**2
    print(f"Single-edge shore blowup: 426577 edges, explicit cut loses {single_cut}")
    # Distinct twins have a common neighbor, and paths between distinct base
    # vertices lift since every multiplicity is positive.
    assert np.all(graph @ multiplicity > 0)
    assert np.all(multiplicity > 0)
    # The 6 anchors in the 158-vertex separator example span the 6-cycle.
    # Removing the 6-cycle edges and omitting the roots gives independent anchors
    # 2-dominating the product. The removed independent-anchor variant need not have diameter 2.
    print("50-vertex base: 175 edges, degree 7, A^2 = 6I-A+J")
    print("150-vertex product: 1050 edges")
    print(f"158-vertex graph: {graph.sum()//2} edges; triangle-free, diameter 2")
    print("Deleting the six anchors separates the root edge from the 1050-edge product")
    print("3010-vertex blowup: 426022 edges, minimum deletion count between 106800 and 140008")


if __name__ == "__main__":
    verify()
