# S1 driver: anneal, then keep only hits that are connected, cyclically 4-edge-connected, girth>=5, with an 18-cycle.
import sys,subprocess,networkx as nx; sys.path.insert(0,'../ga2'); from rnd import cyc3cut
n,iters,s0,k=int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
for sd in range(s0,s0+k):
    o=subprocess.run(['./ann16',str(n),'5','16',iters,str(sd)],capture_output=True,text=True).stdout.split('\n')
    if not o[0].startswith('HIT'): print(sd,o[0],flush=True); continue
    G=nx.Graph(); [G.add_edge(*map(int,l.split())) for l in o[1:] if l.strip()]
    ok=nx.is_connected(G) and not cyc3cut(G)
    print(sd,'HIT','c4ec' if ok else 'has<=3cut', nx.to_graph6_bytes(G,header=False).decode().strip(),flush=True)
