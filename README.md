# Hybrid five-chromatic unit-distance graphs

**Chandan Kumar Shukla**

This collection contains six drawings in the Euclidean plane. Each requires five colours. In every five-chromatic subgraph, each **compulsory junction** must retain at least one incident edge of each specified family. The count below is exact for the inherited drawing.

| Graph | Vertices | Unit edges | Compulsory junctions | Vertex-critical |
|---|---:|---:|---:|---|
| [G1352](graphs/G1352) | 1,352 | 7,716 | 1 | Open |
| [HP4058](graphs/HP4058) | 4,058 | 20,486 | 16 | Yes |
| [HP4860](graphs/HP4860) | 4,860 | 24,550 | 17 | Yes |
| [HP5662](graphs/HP5662) | 5,662 | 28,614 | 18 | Yes |
| [HP6464](graphs/HP6464) | 6,464 | 32,678 | 19 | Yes |
| [HP7266](graphs/HP7266) | 7,266 | 36,742 | 20 | Yes |

## The two geometries in each drawing

[G1352](proofs/paired.md) combines Haugland's heptagonal geometry with de Grey–Moser geometry. The shared vertex has degree 48. Even after deleting any edges or vertices while preserving chromatic number five, the two families must still meet there.

[The five HP drawings](proofs/junctions.md) combine the heptagonal geometry of Heule and Przybocki with the P402 configuration from Sergi Galán's work. In each drawing, deleting any one vertex lowers the chromatic number to four. The [junction table](graphs/junction-audit.json) gives the vertex IDs and degrees in both families.

## Verification

Each graph directory contains exact coordinate data, a five-colouring, four-colour witnesses for the compulsory junctions, a DIMACS edge list and a four-colouring CNF. JSON indices start at zero. DIMACS vertices start at one. Variable 4v+c+1 represents colour c at vertex v. Each vertex must receive at least one colour, and adjacent vertices cannot share a colour. Picking any allowed colour at each vertex then yields a proper colouring.

Run the read-only checker from the repository root with Node.js. It checks the six drawings and the formulas. The commands below also replay the local M602 proof and twelve auxiliary P402 proofs with drat-trim.

```sh
node verify/check.cjs
drat-trim sat/M/M602.cnf sat/M/M602.drat
for f in sat/P402/P402-test-*.cnf; do
  drat-trim "$f" "${f%.cnf}.drat"
done
```

The local SAT certificates and [P402 deletion colourings](sat/P402/P402-deletions.json) support the mathematical arguments above. Each lower bound also uses [published results](sources/README.md). The full graph CNFs are provided for separate checks.
