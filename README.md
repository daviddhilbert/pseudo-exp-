# T-convex valued fields with tempered exponentiation

A Lean 4 formalization of Yimu Yin, *T-convex valued fields with tempered exponentiation*. The
paper builds on *Generalized Euler characteristic in power-bounded T-convex valued fields*
([arXiv:1509.07695](https://arxiv.org/abs/1509.07695)), formalized in
[generalized-Euler](https://github.com/daviddhilbert/generalized-Euler) (pinned at commit
`12da2d7`: release v1.0.4 with seven generic modules moved to hilbert-mathlib). Six generic modules
of this repository are owned by [hilbert-mathlib](https://github.com/daviddhilbert/hilbert-mathlib)
as well; the files here import them under their old names.

## Paper and blueprint

- [`manuscript/tconvex-tempered-exp.pdf`](manuscript/tconvex-tempered-exp.pdf) is the revised paper,
  with its source in [`manuscript/`](manuscript). It supersedes
  [arXiv:2012.09993v1](https://arxiv.org/abs/2012.09993v1) and includes the corrections that the
  formalization led to.
- The [blueprint](https://daviddhilbert.github.io/pseudo-exp-/) is published on GitHub Pages. It
  maps each numbered item of the paper to its Lean declarations, with a dependency graph; its
  sources are in [`blueprint/`](blueprint).

## Status

All four sections are formalized. No declaration uses `sorry`, and none depends on an axiom
other than `propext`, `Classical.choice` and `Quot.sound`. Results of the literature that are not
formalized enter as explicit, named hypotheses. Each section's README lists:

- what is proved;
- the cited results it assumes;
- the claims of the paper that are not formalized, with the reason;
- the places where the formalization led to corrections of the paper.

Section 1 builds the paper's example, the Hahn field `ℝ((t^ℝ))`, as a model of the setting of
Sections 2–4 from cited results, so that their hypotheses can be met.

## Layout

| Folder | Lake package | Section of the paper |
| --- | --- | --- |
| `section 1` | `pseudo_exp_section1` | Introduction by way of an example (formalized last) |
| `section 2` | `pseudo_exp_section2` | Quantifier elimination |
| `section 3` | `pseudo_exp_section3` | Special bijections |
| `section 4` | `pseudo_exp_section4` | Universal additive invariant |

Each section is a Lake package of its own. Sections 3 and 4 require the previous section by path,
and Section 1, which comes last, requires Section 4.
[AGENTS.md](AGENTS.md) is the working agreement.

## Building

Lean 4.35.0 and the Mathlib revision pinned in `section 2/lakefile.toml`. From a section's folder:

```sh
lake build
```

To check that no declaration of a built section depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound` (so in particular that none uses `sorry`), run from the top
of the repository:

```sh
python3 verification/axiom_audit.py "section 2"
```

The workflow [Lean CI](.github/workflows/lean.yml) builds each section's package and runs this
audit on it, on every push to `main` and on pull requests. The workflow
[Lean blueprint](.github/workflows/blueprint.yml) checks the blueprint against the Lean sources,
renders it and publishes it; see [blueprint/README.md](blueprint/README.md).

## License

Everything in this repository is under the Apache License 2.0, the paper in `manuscript/`
included; see [LICENSE](LICENSE).
