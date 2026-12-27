# python3 sum_any.py DIR [DIR ...] : adds the cells of all part files p*.txt; every part number must occur exactly once and be COMPLETE, all with the same S, M, split
import sys,glob,re,collections
T=collections.Counter();B=collections.Counter();seen=collections.Counter();heads=set();bad=[];cpu=0
for d in sys.argv[1:]:
    for f in sorted(glob.glob(d+'/**/p*.txt',recursive=True)):
        t=open(f).read(); m=re.search(r'^COMPLETE S=(\d+) M=(\d+) .*?split (\d+) (\d+)/(\d+).*cpu ([\d.]+)',t,re.M)
        if not m: bad.append(f); continue
        heads.add((m[1],m[2],m[3],m[5])); seen[int(m[4])]+=1; cpu+=float(m[6])
        for x in re.finditer(r'^m=(\d+) D=(\d+) clean=(\d+)(?: bridged=(\d+))?',t,re.M): T[int(x[1]),int(x[2])]+=int(x[3]); B[int(x[1]),int(x[2])]+=int(x[4] or 0)
print('runs (S, M, cut, parts):',heads,'files not complete:',len(bad)); assert len(heads)==1,'mixed runs'
S,M,cut,P=map(int,list(heads)[0]); miss=[i for i in range(P) if seen[i]!=1]; print('parts',len(seen),'of',P,'missing or double:',miss[:20] if miss else 'none','| core hours %.1f'%(cpu/3600)); print('ALL PARTS COMPLETE' if not miss and not bad else 'NOT COMPLETE')
for D in (1,2,3,4,5,6): print('D=%d:'%D,' '.join('%d:%d'%(m,T[m,D]-B[m,D]) for m in range(6,M+1) if (m-D)%2==0 and m+D<=S))
