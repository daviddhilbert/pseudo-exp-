This first release completes the Lean 4 formalization of all four sections of
*T-convex valued fields with tempered exponentiation*. It also publishes the revised paper, which
**replaces the version on arXiv, [arXiv:2012.09993v1](https://arxiv.org/abs/2012.09993v1)**.

**Paper.** [`manuscript/tconvex-tempered-exp.pdf`](https://github.com/daviddhilbert/pseudo-exp-/blob/v1.0.0/manuscript/tconvex-tempered-exp.pdf)
(source alongside) supersedes arXiv:2012.09993v1. It includes the corrections that the
formalization led to:

- Section 1:
  - The citations for the o-minimality and polynomial boundedness of `T_an` are corrected.
  - It is made explicit that `L_T` contains `L_an((−)⁻¹, ⁿ√)`.
  - The `TCVF`-structure on `ℝ((t^ℝ))` is obtained as the unique expansion of a `T`-convex pair.
- Section 2:
  - The `L_TΓ`-theory is named as `T_convex` read in `L_TΓ`.
  - The field of exponents is an ordered subfield of `ℝ`.
  - Statement (*) in the proof of Lemma 2.20 gets a new proof by the monotonicity theorem.
  - The paper now sets `dim(∅) = −∞`, and "nonempty" is added where it is needed.
- Section 3:
  - Definition 3.2 is read on the polydiscs of the `RV`-hull.
  - Remark 3.3 (2) is corrected: the extensions `R_i` act on the image of the hull and reset the frozen coordinates.
  - Lemmas 3.4 and 3.7 are stated for definable `RV`-pullbacks.
  - The proof of Corollary 3.5 is repaired, by induction on the number of coordinates that are not frozen.
  - Theorem 3.8 states the saturation bound and justifies the dimension-0 step.
- Section 4:
  - Example 4.16 is stated for `RV`-pullbacks, with a counterexample for other sets.
  - Standard contractions record each contracted coordinate by a 0/1 flag coordinate, and the lift is dropped.
  - Lemma 4.23 holds modulo `isp`.
  - Corollary 4.22 and Lemmas 4.23–4.24 are stated for sets with graded `KΔ`-coordinates.
  - The proofs of Lemma 4.21, Corollary 4.22 and Lemmas 4.23–4.24 are completed.

**Blueprint.** The [blueprint](https://daviddhilbert.github.io/pseudo-exp-/) maps each numbered item
of the paper to its Lean declarations, with the literature inputs as separate nodes and a
dependency graph. It has 162 nodes, 30 of them literature inputs, and 455 linked declarations.
Its PDF is attached to this release.

**Lean formalization.**

- **Section 2:** quantifier elimination for the universal theory `TKVF` (Theorem 2.13),
  completeness, dimension, and the results up to Remark 2.21.
- **Section 3:** special bijections, from Lemma 3.4 to Lemma 3.9.
- **Section 4:** the universal additive invariant and its diagram (Theorem 4.26), with the kernel
  of the lifting map (Proposition 4.25).
- **Section 1:** the Hahn field `ℝ((t^ℝ))` as a model of the setting of Sections 2–4, for `T` the
  universal part of `Th(ℝ_an)` with field of exponents `ℚ`. It proves the paper's two highlighted
  results for that structure, and with it shows that the hypotheses of Sections 2–4 can be met.
- **Literature inputs.** Results of the literature that the paper cites are explicit, named
  hypotheses. Each section's README lists them with their sources, together with the claims that
  are not formalized and the reason for each.

**Verification.**

- **Toolchain:** Lean 4.35.0, with the Mathlib revision pinned in `section 2/lakefile.toml`.
- **Dependency:** generalized-Euler v1.0.4, the formalization of the earlier paper.
- **No `sorry`:** none of the 8256 declarations (879, 3109, 1760 and 2508 in Sections 1–4) uses
  `sorry`.
- **Axioms:** none of them depends on an axiom other than `propext`, `Classical.choice` and
  `Quot.sound`.
- **CI:** continuous integration builds the four packages and checks the axioms of every
  declaration (`verification/axiom_audit.py`). A second workflow checks the blueprint against the
  Lean sources.

**Assets:**

- `tconvex-tempered-exp.pdf`, the revised paper;
- `blueprint.pdf`, the blueprint.

Everything is under the Apache License 2.0.
