# Working agreement

This project formalizes in Lean 4 the paper Yimu Yin, *T-convex valued fields with tempered
exponentiation*. After the formalization is done to the author's satisfaction, a traditional
mathematical paper is written from it.

## Decisions of the author

- 28 November 2026. The formalization proceeds one section at a time, and each section has its
  own session. Sections 2, 3 and 4 are formalized first. Section 1, the introduction by way of an
  example, is formalized last.
- 28 November 2026. The paper was reviewed with the author before the formalization started. The
  revised manuscript and the review, kept outside version control, are the working source: a section
  is formalized from the statements as the author approved them there.
- 30 November 2026. The formalization is complete. The revised paper, with the corrections the
  formalization led to, is published in `manuscript/` and supersedes arXiv:2012.09993v1. A Lean
  blueprint in `blueprint/` follows it and is published on GitHub Pages.

## Layout

- Section N of the paper is in the folder `section N`. It is a Lake package of its own,
  `pseudo_exp_sectionN`, with the library `PseudoExpSectionN`, modules `PseudoExpSectionN.*` and
  entry point `PseudoExpSectionN.lean`. Section N + 1 requires Section N by path.
- A section's session works inside the folder of its section. It does not edit another section's
  files or the files at the top of the repository, and it commits only the files of its own
  section; when it needs another change it says so and asks.
- Each section keeps its own records (status, targets, cited inputs, hand-over) in its folder, as
  the sibling projects do. Experiments and compiler output go in `.scratch/`.

## Mathematics

- Survey the sibling formalizations before rebuilding a prerequisite. The paper this one builds on,
  *Generalized Euler characteristic in power-bounded T-convex valued fields* (arXiv:1509.07695), is
  formalized in [generalized-Euler](https://github.com/daviddhilbert/generalized-Euler). Related
  developments are in integration-in-ACVF, diamond-integral, special-transformations, ACVF-QE,
  Fubini-theorems and hilbert-mathlib. Read their working agreements, errata and section status
  before relying on a result. Depending on one of their packages (pinned revision and `subDir`) is
  a change the author approves. Those repositories are not edited from here.
- A cited result that is not formalized is taken as an explicit, named hypothesis and listed in the
  section's README with its source, as the sibling projects do.
- Keep the parameter base and the saturation hypotheses visible in the statements. Do not weaken a
  target silently.
- Arguments added to the manuscript during its revision were checked by hand only. Treat them as
  proof plans. When a statement fails in Lean or needs other hypotheses, report it to the author; do
  not change the target without saying so.

## Verification

- The toolchain is Lean 4.35.0 and Mathlib is pinned at the revision in `section 2/lakefile.toml`,
  the same as in the sibling projects. Changing a pin is a deliberate, documented change that the
  author approves.
- A result counts as proved when it compiles without `sorry`, its full type has been inspected, and
  `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. A theorem that assumes
  an open obligation is not a proof of that obligation. Record conditional results and their exact
  scope.
- Ask the author before any step that downloads a toolchain, a Mathlib cache or a dependency, or that
  runs a large build.

```sh
cd "section 2" && lake build
```

## Publication

- Commit and push only on the author's instruction. Before every push, scan the commits for private
  information, as the author's standing instructions require. The review, the working copies of
  the manuscript and private working notes are not published. Only the clean final paper in
  `manuscript/` is published, by the author's decision of 30 November 2026.
  The author approves each change to that paper by name.
- Standing rule for Palomar submissions (author instruction of 16 November 2026, carried over from
  integration-in-ACVF): select a couple of main mathematical results for Palomar, following the
  Special transformations submission example. Whole-paper coverage and registration of every
  section are not submission requirements unless the author explicitly requests them. State exactly
  which results are selected, retain their actual hypotheses, consult Palomar's current guidelines
  directly, and complete its required checks for that selection.
