# Section 3 · Special bijections

Lean 4 formalization of Section 3 of the paper, in progress. Run the following from this
directory.

```sh
lake build
```

The package uses the Lean and Mathlib revisions of the sibling projects and requires Section 2 by
path. Import `PseudoExpSection3` for the public declarations.

## Status

Nothing of this section is formalized yet. [TARGETS.md](TARGETS.md) lists every item of the
section with its intended Lean statement and its prerequisites. [REUSE.md](REUSE.md) holds the reuse
survey and the decisions S1–S6 proposed to the author.

The module `PseudoExpSection3.Basic` only imports Section 2, to check that the package builds
against it.

## Cited hypotheses

None yet. The proposed ones (Yin I, Corollary 5.6 and Lemma 3.24) are listed in TARGETS.md.
