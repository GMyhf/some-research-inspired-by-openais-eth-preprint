# Current manuscript build

This edition adds an abstract before the table of contents and retains the former scope chapter as an unnumbered introduction. Chapters 1–31 and their labels are unchanged. The previous editorial pass revised the statements around the degree-component closure
transfer (Chapter 21), the variable-width budget search (§25.56), the
single-high-digit physical write (§31.46), and the planar odd endpoint
reduction (§31.23d). See [verification scope](SCOPE.md) for the exact
interfaces. The Lean sources and prior kernel replay records are unchanged.

The manuscript was rebuilt with Tectonic 0.17.0 (July 2026 build, cached
TeX bundle v33) using DejaVu Serif, DejaVu Sans Mono and Latin Modern Math.
The patched TeX was the direct input; references settled after the automatic
reruns. The PDF has 553 A4 pages. All 504
LaTeX labels were retained, all 31 numbered chapter
headings were located in the bookmarks and body, and all
385 internal link destinations were in range.
The revised text was checked in the PDF and its target pages were rendered
for inspection:

| Statement | PDF page (counted from the cover) |
| --- | ---: |
| Chapter 21: coefficient image and closure | 266 |
| §25.56: variable-width budget fields | 393 |
| §31.46: origin of the tape head | 541 |
| §31.23d: enabled-arc planar odd endpoint | 553 |

The build reports no undefined references or missing glyphs. The earlier
[first](pdf-build-pass-1.txt) and [second](pdf-build-pass-2.txt) pass logs
are archived evidence for the earlier manuscript, not the source of the
current PDF hash. The current TeX and PDF hashes are listed in
[SHA256SUMS.txt](../SHA256SUMS.txt).
