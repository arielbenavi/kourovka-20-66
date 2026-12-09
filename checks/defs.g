# Kourovka 20.66 search. Own implementation.
# Schmidt (p,q)-group: non-nilpotent, all proper subgroups nilpotent, Sylow p-subgroup normal.
# Edge (p,q) of the N-critical graph of G: G has a Schmidt (p,q)-subgroup.
MinNonNilp:=function(H)   # minimal non-nilpotent?
  return (not IsNilpotent(H)) and ForAll(MaximalSubgroupClassReps(H),IsNilpotent);
end;
EdgesOfSchmidt:=function(H)  # H minimal non-nilpotent: list of (p,q) with Sylow p normal, q the other prime
  local ps,e; ps:=PrimeDivisors(Size(H)); e:=[];
  if Length(ps)<>2 then Error("Schmidt group with <>2 primes"); fi;
  if IsNormal(H,SylowSubgroup(H,ps[1])) then Add(e,[ps[1],ps[2]]); fi;
  if IsNormal(H,SylowSubgroup(H,ps[2])) then Add(e,[ps[2],ps[1]]); fi;
  return e;
end;
# returns record: classes, edge sets per class (edges of a subgroup = union over classes contained)
Analyse:=function(G)
  local ccs,reps,n,own,i,j,edges,sub,H,lat;
  ccs:=ConjugacyClassesSubgroups(G); reps:=List(ccs,Representative); n:=Length(reps);
  own:=List(reps,function(H) if MinNonNilp(H) then return EdgesOfSchmidt(H); else return []; fi; end);
  edges:=[];
  for i in [1..n] do
    edges[i]:=[];
    for j in [1..n] do
      if own[j]<>[] and Size(reps[i]) mod Size(reps[j])=0 and not IsSubset(edges[i],own[j]) then
        # is some conjugate of reps[j] inside reps[i]?
        if ForAny(AsList(ccs[j]),K->IsSubgroup(reps[i],K)) then UniteSet(edges[i],own[j]); fi;
      fi;
    od;
  od;
  return rec(ccs:=ccs,reps:=reps,edges:=edges,own:=own);
end;
Score:=function(H,e)   # how easy is "H has no Schmidt e-subgroup" to prove
  if Size(H) mod (e[1]*e[2])<>0 then return 0; fi;
  if IsAbelian(H) then return 1; fi;
  if IsNilpotent(H) then return 2; fi;
  return 3;
end;
Counterexamples:=function(G)
  local a,n,eG,res,e,bad,all,i,H,A,Bs,b,c,key,fact,seen,mx;
  a:=Analyse(G); n:=Size(G); eG:=a.edges[Length(a.reps)]; res:=[];
  fact:=function(X,Y) return Size(X)*Size(Y)=n*Size(Intersection(X,Y)); end;
  for e in eG do
    bad:=Filtered([1..Length(a.reps)],i->not e in a.edges[i] and Size(a.reps[i])<n);
    if bad<>[] then mx:=Maximum(List(bad,i->Size(a.reps[i]))); bad:=Filtered(bad,i->Size(a.reps[i])*mx>=n); fi;
    all:=[]; for i in bad do for H in AsList(a.ccs[i]) do Add(all,[H,i]); od; od;
    seen:=[];
    for i in bad do A:=a.reps[i];
      Bs:=Filtered(all,x->x[2]>=i and Size(A)*Size(x[1])>=n and fact(A,x[1]));
      for b in Bs do for c in Bs do
        if c[2]>=b[2] and not [i,b[2],c[2]] in seen and Size(b[1])*Size(c[1])>=n and fact(b[1],c[1]) then
          AddSet(seen,[i,b[2],c[2]]);
          Add(res,rec(edge:=e,sizes:=[Size(A),Size(b[1]),Size(c[1])],
             str:=List([A,b[1],c[1]],StructureDescription),
             score:=List([A,b[1],c[1]],X->Score(X,e)),grp:=[A,b[1],c[1]]));
        fi; od; od;
    od;
  od;
  return rec(edges:=eG,cex:=res);
end;
Report:=function(name,G)
  local r,x;
  r:=Counterexamples(G);
  Print(name," |G|=",Size(G)," ",StructureDescription(G)," edges=",r.edges," #cex=",Length(r.cex),"\n");
  for x in r.cex do Print("   CEX edge=",x.edge," sizes=",x.sizes," ",x.str," score=",x.score,"\n"); od;
  return r;
end;
