# SurfaceEnergies blueprint

[Read the 24-page PDF](blueprint.pdf) · [Download the interactive reader](blueprint.html) · [Browse the declaration index](lean_decls)

The PDF opens with a guide to the eight numbered results. Its diagrams show the geometry of the comparison balls, the estimates at successive scales and the role of harmonic replacement.

Save **blueprint.html** locally and open it in a browser. The reader starts at Theorem 3.1. Search by a Lean name or by topic, select a result on the map, or open the Lean tab to see its declaration and proof module. The PDF, typeset mathematics and diagrams are embedded in the file. The 87 links explain mathematical uses of earlier entries. For the exact dependencies in Lean, follow the imports and the proof terms in the [source modules](../SurfaceEnergies).

## Coverage

The 44 entries cover 16 definitions and 28 proved theorems. They consist of 30 declarations in [Frozen](../SurfaceEnergies/Frozen) and 14 in [Supporting](../SurfaceEnergies/Supporting). Each theorem has a corresponding [proof module](../SurfaceEnergies/Providers). For instance, entries 10–12 establish existence, uniqueness and the estimates for any harmonic replacement. Entries 41–44 define the operator, characterize it and give both estimates for the named replacement.

The [Lean interface tests](../tests/Interfaces.lean) also check eight background definitions from [ASU](../ASU/Frozen). This brings their total to 24 definitions and 28 theorem statements. The [mathematical notes](../docs/ERRATA-AND-DEVIATIONS.md) explain the scope of the conclusions and the conventions used in Lean.

## Check the editions

Run the following command from the repository root with Python 3.10 or newer. It uses only the standard library.

```sh
python3 -B blueprint/build.py --check
```

The checker compares the index, Lean declarations, proof modules, articles and links. It checks the build fingerprint, including the PDF page map, and verifies that the embedded PDF is byte-for-byte identical to the print edition. See the [project verification instructions](../README.md#build-and-verify) for the separate Lean checks.

## Regenerate both editions

The [entry files](src/nodes) supply the mathematical text for both editions. The [contents](src/contents.tex) specify their order. The [print template](src/blueprint.tex) uses `amsart`, pdfLaTeX and TikZ. Use a TeX installation with the packages listed in that template and Node.js 20 or newer with the [build dependencies](package.json) installed in this directory or available through `NODE_PATH`. These are KaTeX 0.16.22 and @viz-js/viz 3.25.0.

From the repository root, run

```sh
python3 -B blueprint/build.py
```

The builder typesets the PDF, reads its page labels, renders the interactive edition and checks both files. It uses Viz.js only during generation. The [KaTeX license](KATEX-LICENSE.txt) accompanies the embedded styles and fonts. See the [Apache license](../LICENSE) and [notices](../NOTICE.md) for credits and reuse.
