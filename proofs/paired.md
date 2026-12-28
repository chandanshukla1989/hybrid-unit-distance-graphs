# G1352 and its compulsory junction

The graph has 1,352 vertices and 7,716 unit edges. Its two edge families meet at vertex 108, whose degree is 48. Of these edges, 39 belong to H and nine to M. The two exclusive parts also have one direct link, (708,751). All indices here are zero-based.

## Geometry

In [G1352.json](../graphs/G1352/G1352.json), write z = exp(2πi/7), w = exp(2πi/3) and ρ = (91 + i√935)/96. A point is h + ρm. The first twelve integers give 7h in the basis 1,z,…,z⁵,w,wz,…,wz⁵. The final four (a,b,c,d) give 12m = a + b√33 + i(c√3 + d√11). The types in the edge triples are 0 for H, 1 for M and 2 for the direct link. Its length is |2 − 8ρ/3| = 1. The grid1e10 values are plotting approximations.

## Chromatic number

By the [H751 terminal lemma](../sources/README.md), vertices 108 and 708 have equal colours in every proper four-colouring of H. The [H formula](../sat/H/H751-unequal.cnf) tests the contrary condition. Its proof is an external input.

The local M indices 0 and 1 correspond to 108 and 751. The [M602 formula](../sat/M/M602.cnf) adds the constraint that these two colours differ. Fixing the three mutually adjacent vertices listed in [M602.json](../sat/M/M602.json) to colours 0,1,2 is justified by colour permutation. The [DRAT proof](../sat/M/M602.drat) rules out that formula. Thus 708 and 751 must both have the colour of 108. Their unit edge gives a contradiction. The colour5 vector provides a proper five-colouring.

## Why the junction is compulsory

Each entry in incidentTests assigns four colours to all vertices. For type 0 its only conflicts are 14 H edges incident with vertex 108. For type 1 its only conflicts are four M edges incident with 108. A five-chromatic subgraph must keep an edge from each conflict set. Vertex 108 therefore retains incidences from both families in every such subgraph. The separate linkTests witness makes the direct link indispensable as well. These arguments make no claim of full vertex-criticality for G1352.
