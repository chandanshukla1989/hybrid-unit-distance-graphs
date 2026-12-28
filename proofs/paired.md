# Proofs for the G drawings

## What the data establish

Every full drawing has a proper five-colouring in its JSON file. The lower bounds combine published heptagonal constraints with explicit small SAT refutations or inclusion of an already certified graph. The input lemmas are [credited here](../sources/README.md). We use H740 with two terminals forced **different** at distance √3, and H751 and H1066 with terminals forced **equal** at distance 2. The [H files](../sat/H) give the coordinates, formulas testing the opposite conditions and the local-to-global maps used below. The underlying external proofs are cited inputs. We do not claim independent full-graph SAT runs on every drawing.

The [M files](../sat/M) and [M954 files](../sat/M954) each give a coordinate list M, additional unequal pairs and three mutually adjacent vertices pre fixed to colours 0,1,2. This fixing is valid by colour permutation. Each matching CNF and DRAT pair certifies the impossibility of the indicated four-colouring. The extra inequalities are logical constraints only. The published unit edges are in the graph directories.

## Exact coordinates

Use z = exp(2πi/7), w = exp(2πi/3) and T = exp(πi/3). Each ordinary row represents h + ρm. Its first twelve integers give 7h in the basis 1,z,…,z⁵,w,wz,…,wz⁵. Its last four (a,b,c,d) give 12m = a + b√33 + i(c√3 + d√11). In G1352, G2019 and G2045, ρ = (91 + i√935)/96. In the other ordinary drawings, ρ = (7 + i√15)/8.

The edge triples are [i,j,type], with types 0 for H, 1 for M and 2 for separate links. The verifier checks exact squared norms for pure edges. A mixed link has length |2 − 8ρ/3| = 1 for the first rotation or |2 − 2ρ| = 1 for the second, up to a unit factor. An interval test screens all other pairs for possible unit distances and coincidences. The junction rows give the index, H degree and M degree. The linkTests entries give a four-colouring with exactly the indicated link in conflict. That link and its two endpoints must occur in every five-chromatic subgraph.

## A shared point and one link

In G1352 the H751 terminals are at 0 and 2. The M602 pair at 0 and 8/3 must have equal colours by [this refutation](../sat/M/M602.drat) of unequal colours. Thus both remote terminals would have the colour of the common origin O. Their unit edge makes this impossible.

G2019 has the same argument with H1066 and M954. The [M954 trace](../sat/M954/M954.drat) uses the 954-point numbering directly. G2045 contains G2019. Its added points retain a proper five-colouring.

## A shared point and three links

For G1721 and G1724 the H751 maps force equality on the three pairs (0,2), (1,−1+2T) and (2T²,0). Give 0,1,T colours 0,1,2. The point 1+T sees 2,1,T, so it takes colour 3. Then 2T sees −1+2T,T,1+T, forcing colour 0. Hence all three H endpoints 2,2T,2T² have the colour of O. Each link therefore requires its M endpoint to differ from O. The three inequalities together contradict the corresponding M trace for [G1721](../sat/M/G1721-M.drat) or [G1724](../sat/M/G1724-M.drat).

G2377 uses four H740 inequalities. They require different colours on each of (1+T,0), (2T,1), (T,2), (T,2T²). Give 0,1,T colours 0,1,2. The first constraint forces 1+T to colour 3. The next two force 2T and 2 to colour 0. The three neighbours T,T²,2T of T+T² have distinct colours. Thus T+T² and T², together with the last inequality against T, force 2T² to colour 0. Again all three remote H endpoints have the colour of O. The [G2377 M trace](../sat/M/G2377-M.drat) excludes all three required inequalities on the other side. [G2393](../sat/M/G2393-M.drat) has its own M trace.

The following inclusions are checked on the exact coordinate rows, with all unit pairs retained.

| Contained graph | Larger drawings |
|---|---|
| G1721 | G1723, G1725, G1729 |
| G1724 | G1728, G1732 |
| G2019 | G2045 |
| G2377 | G2385, G2393, G15268 |
| G2393 | G2790 |
| G3734 | G39383 |

## G3734 and its four compulsory junctions

The first two H751 maps force the colour equalities with 2 and 2T just proved. Three more H751 maps force equality on the remaining translated pairs. The five resulting links impose these inequalities in the M302 numbering.

| M pair | Unit edge in G3734 |
|---|---|
| 5,8 | 8,1009 |
| 5,2 | 2,421 |
| 69,279 | 279,1592 |
| 72,89 | 89,2342 |
| 75,126 | 126,3092 |

The [M302 refutation](../sat/M/G3734-M.drat) excludes their conjunction. There are 2,056 mixed vertices in the full drawing. For each of 5, 69, 72 and 75 the incidentTests table gives a four-colouring whose conflicts are restricted to the incident H edges and another restricted to the incident M edges. A five-chromatic subgraph must keep both types there. The 20,524-edge list keeps all H edges, all M edges within the first 302 vertices, and the five links. The same lower bound applies, and exactly the four listed junctions remain. This proves sharpness in the given drawing. The deletion4 table covers fourteen vertices. Full vertex-criticality of G3734 is open.

## Disjoint pairs in G2976 and G4041

Here each of five groups is H1066, M954 or a singleton. The two marked points of each nonsingleton group must have the same colour. There is exactly one unit link between each pair of groups, with endpoints at marked points or singletons. Four colours would therefore properly colour the complete graph on five vertices. Each of the ten links has its own four-colouring after deletion. These are separate examples of interaction by links, without shared vertices.

For the exact coordinates, use the H and M tables in pair-tables.json. For ordered terminals (a,b), the point is a + (b−a)h/2 in H or a + (b−a)3m/8 in M. The arrays start and pointsIn1e10Units give the group offsets and plotting coordinates.

* G4041 has groups H,M,H,M and the singleton 0. Take a = (1−t²+2it)/(1+t²), b = a/T, x = Re(a) + √(4−(Im(a)−1/2)²), p = x+i/2, q = x+1−i/2. Use a root of |b−q|² = 64/9 in (0.46,0.465). The marked pairs are (a,p), (b,q) and their complex conjugates.
* G2976 has groups H,M,M and singletons 0,1. Take the root in (1.56,1.57) of 27t³ = 55(t²−t+1). Set ℓ = √(3/(t²−t+1)), k = tℓ. Choose a on the upper unit semicircle with |1−a| = ℓ and put b = Ta, c = T²a. The points d,e on the unit circle about 1 satisfy |d−a| = 2 and |e−b| = 8/3, with the signs specified by the verifier. Put f = 1+T(d−1). The pairs are (a,d), (b,e), (c,f). The identities ℓ²+k²−ℓk = 3 and k³ = 55ℓ/9 give (3−ℓ²)/ℓ = (55/9−k²)/k. Since 1−a and (1−c)/T are parallel with the same orientation and |1−c| = k, this gives |f−c| = 8/3.

## Reproduction

From a clean output directory run `node ../verify/paired.cjs` using the path to your checkout. This checks unit contacts and the listed colourings, writes full graph files and local formulas, regenerates the six M traces in sat/M, and checks the supplied M954 trace. Add `--geometry-only` to omit the M refutations. The full output takes more disk space than the source tables. The [G summary](../graphs/G-summary.json) covers the seventeen drawings using common coordinate rows. The two disjoint examples use their own pair tables.
