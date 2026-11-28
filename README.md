# T-convex valued fields with tempered exponentiation

A Lean 4 formalization, in progress, of Yimu Yin, *T-convex valued fields with tempered
exponentiation*. The paper builds on *Generalized Euler characteristic in power-bounded T-convex
valued fields* ([arXiv:1509.07695](https://arxiv.org/abs/1509.07695)), formalized in
[generalized-Euler](https://github.com/daviddhilbert/generalized-Euler).

## Status

The project is set up. No result of the paper is formalized yet.

## Layout

| Folder | Lake package | Section of the paper |
| --- | --- | --- |
| `section 1` | — | Introduction by way of an example (formalized last) |
| `section 2` | `pseudo_exp_section2` | Quantifier elimination |
| `section 3` | `pseudo_exp_section3` | Special bijections |
| `section 4` | `pseudo_exp_section4` | Universal additive invariant |

Each section is a Lake package of its own and requires the previous one by path.
[AGENTS.md](AGENTS.md) is the working agreement.

## Building

Lean 4.35.0 and the Mathlib revision pinned in `section 2/lakefile.toml`. From a section's folder:

```sh
lake build
```

## License

Everything in this repository is under the Apache License 2.0; see [LICENSE](LICENSE).
