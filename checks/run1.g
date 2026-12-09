Read("defs.g");
# positive control: the claimed counterexample AGL(3,2)
G:=First(AllPrimitiveGroups(NrMovedPoints,8),g->Size(g)=1344);;
Report("AGL(3,2)",G);
# negative controls: soluble groups must give no counterexample (known theorem for soluble factors)
for id in [[24,12],[48,48],[72,40],[36,10]] do Report(Concatenation("Small",String(id)),SmallGroup(id)); od;
QUIT;
