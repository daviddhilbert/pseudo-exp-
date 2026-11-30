# Section 1 · Introduction by way of an example

The introduction is formalized last, after Sections 2–4.

## A model of the setting

Nothing in Lean shows yet that the setting of Sections 2–4 has a model. For example,
`eliminatesQuantifiers_TKVF` (Theorem 2.13) would hold trivially if `TKVF` had none. Section 1
builds the example of the paper, the Hahn field `ℝ((t^ℝ))`, and is to supply this model (decided by
the author on 30 November 2026). The intended model:

- `T = Th(ℝ_an)`, with exponent field `E = ℚ`;
- `T_exp = Th(ℝ_an,exp)` in `L ∪ {exp, log}`;
- `M = ℝ((t^ℝ))`, with `vv(x) = sign(x)·e^{−v(x)}`, `ac` the leading coefficient,
  `π(c) = c·t^{−log|c|}`, and `𝒪` the convex hull of `ℝ`;
- for the results that assume saturation, a `κ`-saturated elementary extension of it.

The goal is a term of `TKVFModel hT hexp M`, and with it `(TKVF hT Texp).IsSatisfiable`. Results
about `ℝ_an` and `ℝ_an,exp`, such as quantifier elimination and universal axiomatization, enter as
cited hypotheses.

## Status

Planning only (30 November 2026); no Lean code yet. [TARGETS.md](TARGETS.md) lists every claim of
Section 1 with its intended Lean statement, prerequisites and status. [REUSE.md](REUSE.md) holds
the reuse survey and the decisions S1–S8 proposed to the author.

One point about the intended model is open with the author (decision S1). Section 2's
`Hypogenous` requires `T` to consist of universal sentences (Mathlib's `Theory.IsUniversal`), and
no complete theory does. So in Lean, `T` is the set of universal sentences true in `ℝ_an` (in the
language `L_an((-)^{-1}, (ⁿ√-)_n)`), and `T_exp` likewise. By DMM94 they axiomatize `Th(ℝ_an)` and
`Th(ℝ_an,exp)`. The model is unchanged.
