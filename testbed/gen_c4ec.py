# Random cubic graphs, girth >= G, cyclically 4-edge-connected, order n. Output graph6.
# usage: python3 -I gen_c4ec.py n count girth seed
import sys, random, itertools, networkx as nx
n,cnt,g,seed=map(int,sys.argv[1:5]); rnd=random.Random(seed)
def cyc4ec(G):
    # cubic: cyclically 4-ec iff every 3-edge cut isolates a vertex; check all 3-edge cuts via 2-edge-connectivity + brute force on 3 edges
    if nx.edge_connectivity(G)<3: return False
    E=list(G.edges())
    # exact: enumerate 3-subsets only for cuts: a 3-edge cut separating two cycles <=> exists non-trivial cut; test via contracting
    for a,b,c in itertools.combinations(E,3):
        H=G.copy(); H.remove_edges_from((a,b,c))
        if not nx.is_connected(H):
            comps=list(nx.connected_components(H))
            if all(len(C)>1 for C in comps): return False
    return True
out=0; tries=0
while out<cnt and tries<200000:
    tries+=1
    G=nx.random_regular_graph(3,n,seed=rnd.randrange(1<<30))
    if nx.girth(G)<g or not nx.is_connected(G): continue
    if not cyc4ec(G): continue
    print(nx.to_graph6_bytes(G,header=False).decode().strip()); out+=1
sys.stderr.write(f"n={n} made {out} in {tries} tries\n")
