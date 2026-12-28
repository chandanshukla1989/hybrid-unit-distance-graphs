# Hybrid five-chromatic unit-distance graphs

**Chandan Kumar Shukla**

How much of the interaction between two geometric families must survive in a five-chromatic subgraph? The examples here distinguish a shared point from a **compulsory junction**. At such a junction every subgraph that still requires five colours must keep an incident edge from each of two specified families. This condition refers to the given drawing and its edge classes.

The HP and WHP series combine heptagonal geometry with a 402-point configuration from Sergi Galán's work. Each series has examples with 16, 17, 18, 19 and 20 compulsory junctions. The earlier G examples combine heptagonal and de Grey–Moser geometries. Direct links between exclusive vertices are counted separately.

A five-colouring proves the upper bound. The lower bounds use four-colour obstructions, with each dependency stated separately. A full drawing includes every unit pair. An edge-deleted version keeps the coordinates and lists the retained edges explicitly.

## Two series with compulsory junctions

Each entry gives the vertex count in the name, followed by the full and retained edge counts. All ten graphs and their ten edge-deleted versions are vertex-critical. The [proof and verification instructions](proofs/junctions.md) distinguish the inherited results from the finite checks.

| Compulsory junctions | HP | Full | Retained | WHP | Full | Retained |
|---:|---|---:|---:|---|---:|---:|
| 16 | [HP4058](graphs/HP4058) | 20,486 | 20,378 | [WHP4048](graphs/WHP4048) | 20,391 | 20,283 |
| 17 | [HP4860](graphs/HP4860) | 24,550 | 24,418 | [WHP4850](graphs/WHP4850) | 24,455 | 24,323 |
| 18 | [HP5662](graphs/HP5662) | 28,614 | 28,458 | [WHP5652](graphs/WHP5652) | 28,519 | 28,363 |
| 19 | [HP6464](graphs/HP6464) | 32,678 | 32,498 | [WHP6454](graphs/WHP6454) | 32,583 | 32,403 |
| 20 | [HP7266](graphs/HP7266) | 36,742 | 36,538 | [WHP7256](graphs/WHP7256) | 36,647 | 36,443 |

[Junction audit](graphs/junction-audit.json) · [SAT instances and proofs](sat/P402) · [P402 deletion colourings](sat/P402/test9-12/P402-deletions.json)

See [sources and credits](sources/README.md) and the [verification program](verify/junctions.cjs). All graphs are considered in the Euclidean plane. Edges may cross.

## Heptagonal and de Grey–Moser drawings

The junction column counts all vertices incident to both H and M edges in the full drawing. Each direct link is counted separately. The counts alone do not prove necessity. In G3734, for instance, the full drawing has 2,056 junctions. Exactly **four** are compulsory. The [20,524-edge version](graphs/G3734/G3734-trim.edge) attains that bound on the same 3,734 vertices.

| Graph | Edges | Junctions in full drawing | Direct links | Unoriented directions |
|---|---:|---:|---:|---:|
| [G1352](graphs/G1352) | 7,716 | 1 | 1 | 58 |
| [G1721](graphs/G1721) | 9,986 | 1 | 3 | 60 |
| [G1723](graphs/G1723) | 10,002 | 1 | 3 | 60 |
| [G1724](graphs/G1724) | 10,013 | 1 | 3 | 60 |
| [G1725](graphs/G1725) | 9,994 | 11 | 3 | 60 |
| [G1728](graphs/G1728) | 10,021 | 11 | 3 | 60 |
| [G1729](graphs/G1729) | 10,001 | 9 | 3 | 60 |
| [G1732](graphs/G1732) | 10,028 | 9 | 3 | 60 |
| [G2019](graphs/G2019) | 12,069 | 1 | 1 | 58 |
| [G2045](graphs/G2045) | 12,244 | 1 | 1 | 58 |
| [G2377](graphs/G2377) | 14,899 | 1 | 3 | 60 |
| [G2385](graphs/G2385) | 14,914 | 9 | 3 | 60 |
| [G2393](graphs/G2393) | 15,007 | 1 | 3 | 60 |
| [G2790](graphs/G2790) | 17,572 | 1 | 3 | 60 |
| [G3734](graphs/G3734) | 22,063 | 2,056 | 5 | 60 |
| [G15268](graphs/G15268) | 121,493 | 3,002 | 324 | 60 |
| [G39383](graphs/G39383) | 375,247 | 21,152 | 8 | 60 |

Two further drawings have disjoint parts and ten indispensable links each. [G2976](graphs/G2976) has 17,882 edges and [G4041](graphs/G4041) has 24,146. These links connect five groups without a shared vertex.

The [proofs for these nineteen examples](proofs/paired.md) describe the different terminal constraints, the four compulsory junctions and the disjoint cases. See the [verification program](verify/paired.cjs), [H formulas](sat/H), [M certificates](sat/M) and [954-point certificate](sat/M954). Full vertex-criticality is claimed only for the HP and WHP series here.

## Reading and checking the files

* [Graphs](graphs) contains 29 distinct drawings and 11 additional edge-deleted versions. Each name ends in the number of vertices. The JSON files include the coordinates or their exact tables, the unit edges and a five-colouring. For HP and WHP the one JSON file in each directory covers both edge sets. The two disjoint drawings use their accompanying pair tables and the formulas in the proof.
* The .edge files use DIMACS edge format with one-based indices. JSON vertices and colours use zero-based indices. An edge-deleted drawing keeps the distances of all omitted pairs. Use the matching edge file to study that subgraph.
* Each graph has a four-colouring CNF. Variable 4v+c+1 represents colour c at vertex v. Each vertex receives at least one colour, and adjacent vertices may share none. Selecting one allowed colour at each vertex gives a proper colouring. The local tests may also fix colours or require at most one per vertex. A formula alone does not certify unsatisfiability.
* The 19 DRAT traces under [sat](sat) certify the indicated **local** four-colour obstructions. The written proofs explain how they combine with the cited results. The [H and P proof](proofs/junctions.md) includes the vertex-deletion argument. Local tests can be replayed with drat-trim.

Run from the repository root with a current Node.js. The verification scripts write results into the working directory. No npm packages are required.

```sh
mkdir -p checks
cat graphs/G39383/G39383.cnf.0[1-5] > checks/G39383.cnf
drat-trim sat/P402/test1-8/P402-test-1.cnf sat/P402/test1-8/P402-test-1.drat
drat-trim sat/M/G3734-M.cnf sat/M/G3734-M.drat
cd checks
node ../verify/junctions.cjs
node ../verify/paired.cjs
```

The five numbered G39383 parts concatenate in numeric order. The verifier also writes the complete CNF directly. The two drat-trim commands are optional external cross-checks. Use `--geometry-only` with either Node.js command to skip the SAT checks.
