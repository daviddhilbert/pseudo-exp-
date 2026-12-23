# Lean blueprint

The blueprint follows the paper in [`manuscript/`](../manuscript), *T-convex valued fields with
tempered exponentiation*, which supersedes [arXiv:2012.09993v1](https://arxiv.org/abs/2012.09993v1).

Each node gives:

- the paper's number;
- a short restatement;
- the Lean declarations that formalize it;
- the statements its proof uses.

Amber nodes are results from the literature that the Lean theorems take as hypotheses. A
sentence beginning "Lean:" marks a node whose Lean statement differs from the paper, and a
sentence beginning "Not formalized:" marks a claim that is not formalized and gives the reason.

## Build

You need Python, Graphviz with its development headers and, for the PDF, a LaTeX distribution
with `latexmk`. From the repository root:

```sh
python3 scripts/check_blueprint.py
python -m pip install -r blueprint/requirements.txt
(cd blueprint/src && plastex -c plastex.cfg web.tex)
(cd blueprint/src && latexmk -output-directory=../print print.tex)
```

The Lake packages live in subfolders, so the build calls the renderers that `leanblueprint web`
and `leanblueprint pdf` wrap directly. The workflow
[`blueprint.yml`](../.github/workflows/blueprint.yml) runs these steps on every change and
publishes the result on GitHub Pages.

The output:

- `blueprint/web/index.html` is the web version; select **Open the dependency graph** there for
  the graph.
- `blueprint/print/print.pdf` is the PDF.

## Files

- `src/content.tex` holds the introduction and inputs one chapter per section of the paper
  (`src/chapter1.tex` to `src/chapter4.tex`).
- `src/source-links.tsv` gives the source line of every linked declaration at the commit in
  `src/source-pin.txt`; `src/shared-links.tsv` does the same for the declarations owned by
  hilbert-mathlib.
- `scripts/check_blueprint.py` checks that:
  - every label is defined once;
  - every `\uses` target exists;
  - the graph has no cycle;
  - every declaration exists in the Lean sources;
  - the links point at the declaration lines.

After a change to the Lean sources, commit it and run
`python3 scripts/check_blueprint.py --write --pin <commit>`.

## Attribution

The scaffolding (`src/dependency_graph.py`, `src/source_links.py`, `scripts/check_blueprint.py`,
and the web and print layout) is adapted from the Apache-2.0 blueprint of
[generalized-Euler](https://github.com/daviddhilbert/generalized-Euler). That blueprint in turn
adapts the MIT-licensed blueprints of
[special-transformations](https://github.com/daviddhilbert/special-transformations) and
[ACVF-QE](https://github.com/daviddhilbert/ACVF-QE). The renderer is Patrick Massot's
`leanblueprint` 0.0.20.
