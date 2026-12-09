import sys,subprocess,random,itertools,networkx as nx
def cyc3cut(G):  # True if a cyclic <=3 edge cut exists
    E=list(G.edges())
    for k in (2,3):
        for T in itertools.combinations(E,k):
            H=G.copy(); H.remove_edges_from(T)
            if nx.number_connected_components(H)>1 and sum(1 for c in nx.connected_components(H) if H.subgraph(c).number_of_edges()>=len(c))>=2: return True
    return False
if __name__=="__main__":
  pass
def main():
  random.seed(int(sys.argv[1]))
  for t in range(int(sys.argv[2])):
      n=int(sys.argv[3])
      while True:
          G=nx.random_regular_graph(3,n,seed=random.randrange(10**9))
          if nx.is_connected(G) and nx.girth(G)>=5 and not cyc3cut(G): break
      G=nx.convert_node_labels_to_integers(G)
      open('r.el','w').write(f"{n} {G.number_of_edges()}\n"+"".join(f"{u} {v}\n" for u,v in G.edges()))
      o=subprocess.run(['./gz','6',str(n-4),'25','12',str(t)],stdin=open('r.el'),capture_output=True,text=True,timeout=200).stdout.strip()
      bad=[x for x in o.split() if not x.startswith('0') and x.split(':')[1][0]!='0']
      print(n,'stuck:',bad if bad else 'none', nx.to_graph6_bytes(G,header=False).decode().strip() if bad else '',flush=True)
if __name__=="__main__": main()
