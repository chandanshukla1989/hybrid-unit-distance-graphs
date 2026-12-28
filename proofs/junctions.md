# Why the 16–20 junction examples require five colours

## Coordinates and files

JSON uses zero-based indices. DIMACS uses one-based vertex labels. The two edge lists edgesH and edgesP together contain all unit pairs. The vector proper5 gives the five-colouring.

Write z = exp(2πi/7), w = exp(2πi/3). An H row gives the coefficients of 7h in the ordered basis 1,z,…,z⁵,w,wz,…,wz⁵. A P row (a,b,c,d) gives 12p = a + b√33 + i(c√3 + d√11). The array base maps H indices into the graph, with −1 at the absent origin o. For (u,v) in Rlist define

    r = ((7 + i√15)/8) (u + iv√3)² / (u² + 3v²).

The hub of that index has coordinate 8r/3. In a P copy with direction index dir and local map ids, the coordinate of ids[j] is the coordinate of ids[109] plus r·p[j]. Local rows 109 and 218 are 0 and 8/3. The grid1e10 values are approximations for plotting. The verifier checks the exact within-family norms and scans potential additional contacts with outward-rounded interval bounds.

## Lower and upper bounds

Use the [cited results](../sources/README.md) that the 449-point H graph and Galán's 803-point graph need five colours. The latter consists of two copies of P402 sharing terminal 109, with a single additional edge joining their remote terminals. Their relative rotation is (119 + 3i√247)/128. If a four-colouring distinguished terminals 109 and 218, two copies of it could be permuted to agree at 109 and differ across the extra edge. Hence each intact P copy forces equality.

The seven neighbours of o correspond to seven roots. Each root has the same colour as its tip. Each tip has a unit edge to its assigned hub. Consecutive hubs have the same colour because they share an intermediate terminal through two equality constraints. In a four-colouring one could therefore give o the common hub colour. This contradicts the chromatic number of H. The explicit proper5 vector gives the other bound.

## Auxiliary SAT checks for the P402 equality

The five drawings use every unit edge. The [local SAT tests](../sat/P402) additionally show that terminal equality persists under twelve successive edge omissions in the P402 constraint. The artificial edge (109,218) expresses unequal terminal colours only in a SAT test. When edge xy is removed, any new counterexample must colour x and y alike. Adjacent a,b in the union of their remaining neighbourhoods then give three distinct colours on the merged pair, a and b. Relabel them 0,1,2. The pinned instance is refuted by reverse unit propagation (RUP). Induction preserves equality through all twelve omissions. The twelve checks use 75,899 RUP steps in total, including final contradictions.

## Compulsory junctions

For every listed junction v, incidentTests gives one four-colouring for each type, 0 for H and 1 for P. Its nonempty list of conflicts lies entirely on edges of that type incident to v. Any five-chromatic subgraph must retain at least one conflict from each list. The columns of each junction row are vertex, H degree, P degree, and number of mixed vertices after deleting that vertex.

## Vertex-criticality

The 449-point H graph is vertex-critical by the cited result. For a deleted non-root H vertex, extend a four-colouring of H minus that vertex by assigning all hubs the colour of o and the tips their root colours. This invokes 441 inherited cases per graph. For every root there is also a four-colouring of H with just its spoke in conflict. The verifier checks these seven witnesses.

The P402 deletion table admits distinct terminal colours after deletion of any internal point. An intact copy accepts any common terminal colour. A copy lacking one terminal accepts any colour at the surviving terminal. These statements follow by permuting colours.

* For a missing root, a missing tip or a deletion internal to their P copy, use the corresponding one-spoke witness. Give all hubs the colour of o. Where present, give the affected tip a different colour.
* For a missing hub, use the checked colouring of H minus o. Give hubs to the left colour 3 and those to the right colour 1. The same division at a damaged connector works for a missing intermediate point or an internal deletion in that connector. Each surviving spoke is proper by the ordered root-colour check.

Three colours after a vertex deletion would allow the fifth-colour obstruction to be coloured with four by restoring the vertex in a fresh colour. Thus deleting any vertex leaves chromatic number exactly four.

## Checking the data

Run `node verify/check.cjs` at the repository root. It checks the drawings, colourings, incident conflicts, P402 deletion witnesses, spoke witnesses and correspondence of the CNF files with the edge lists and constraints. Replay the individual SAT traces with drat-trim using the [instructions](../README.md#verification). The cited chromatic numbers of H and Galán's graph and the vertex-criticality of H are inputs.
