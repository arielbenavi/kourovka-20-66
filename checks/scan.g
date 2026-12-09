Read("defs.g");
# Scan 1: non-soluble transitive groups of degree <= 10 with order <= 3000
for d in [5..10] do for k in [1..NrTransitiveGroups(d)] do
  G:=TransitiveGroup(d,k);
  if not IsSolvableGroup(G) and Size(G)<=3000 then Report(Concatenation("T",String(d),"_",String(k)),G); fi;
od; od;
# Scan 2: non-soluble SmallGroups of order 672..1344 (an earlier scan covered <= 660), at most all groups per order
for n in [60..1344] do
  if n mod 60=0 or n mod 168=0 or n mod 504=0 or n mod 1092=0 then   # order of a non-soluble group is divisible by the order of a minimal simple group (60,168,360,504,660,1092 below 2000; 360,660 are multiples of 60)
    if n<>1024 then
      for G in AllSmallGroups(n,IsSolvableGroup,false) do Report(Concatenation("S",String(IdGroup(G))),G); od;
      Print("# order ",n," done\n");
    fi;
  fi;
od;
QUIT;
