# Building the two editions

[Paper6_working.tex](Paper6_working.tex) is the typesetting source for the [verification edition](../Paper6.pdf). [Paper6_Reading_Offline.tex](Paper6_Reading_Offline.tex) produces the [reading edition](../Paper6_Reading.pdf). The [verification manuscript](../Paper6.tex) and [reading manuscript](../Paper6_Reading.tex) also have standard-package editable sources.

Place [KaTeX Math Bold Italic 0.16.22](https://cdn.jsdelivr.net/npm/katex@0.16.22/dist/fonts/KaTeX_Math-BoldItalic.ttf) in this directory. Its SHA-256 is `f9377ab0271cda59af24bcffbd46a4d0c8a3572ffafdbb38de2ad5ea7b0d5ee5`.

With XeLaTeX, run the following commands from this directory:

```sh
for name in Paper6_working Paper6_Reading_Offline; do
  xelatex -interaction=nonstopmode -halt-on-error "$name.tex"
  xelatex -interaction=nonstopmode -halt-on-error "$name.tex"
done
```

Repeat a build if its log asks to rerun for cross-references. Copy `Paper6_working.pdf` to `../Paper6.pdf` and `Paper6_Reading_Offline.pdf` to `../Paper6_Reading.pdf`. Keep the [evidence catalogue](../EVIDENCE_CATALOG.md) alongside the distributed PDFs for their relative links. XeTeX, package, font, and metadata differences can affect pagination or PDF hashes.
