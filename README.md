# Hybrid five-chromatic unit-distance graphs

**Chandan Kumar Shukla**

How much of the interaction between two geometric families must survive in a five-chromatic subgraph? The examples here distinguish a shared point from a **compulsory junction**. At such a junction every subgraph that still requires five colours must keep an incident edge from each of two specified families. This condition refers to the given drawing and its edge classes.

The HP and WHP series combine heptagonal geometry with a 402-point configuration from Sergi Galán's work. Each series has examples with 16, 17, 18, 19 and 20 compulsory junctions. The earlier G examples combine heptagonal and de Grey–Moser geometries. Direct links between exclusive vertices are counted separately.

A five-colouring proves the upper bound. The lower bounds use four-colour obstructions, with each dependency stated separately. A full drawing includes every unit pair. An edge-deleted version keeps the coordinates and lists the retained edges explicitly.

## Two series with compulsory junctions

Each entry gives the vertex count in the name, followed by the full and retained edge counts. All ten graphs and their ten edge-deleted versions are vertex-critical. The [proof and verification instructions](proofs/junctions.md) distinguish the inherited results from the finite checks.

| Compulsory junctions | HP | Full | Retained | WHP | Full | Retained |
|---:|---|---:|---:|---|---:|---:|
| 16 | HP4058 | 20,486 | 20,378 | WHP4048 | 20,391 | 20,283 |
| 17 | HP4860 | 24,550 | 24,418 | WHP4850 | 24,455 | 24,323 |
| 18 | HP5662 | 28,614 | 28,458 | WHP5652 | 28,519 | 28,363 |
| 19 | HP6464 | 32,678 | 32,498 | WHP6454 | 32,583 | 32,403 |
| 20 | HP7266 | 36,742 | 36,538 | WHP7256 | 36,647 | 36,443 |

See [sources and credits](sources/README.md) and the [independent verifier](verify/junctions.cjs). All graphs are considered in the Euclidean plane. Edges may cross.
