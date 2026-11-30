# TTT

The formalization of *Directed type theory, with a twist* (Chu, North), which introduces Twisted
Type Theory (TTT), in a fork of Lean 4 with user-declared rewrite rules, in the style of Agda's
`{-# REWRITE #-}` pragma (Cockx, Tabareau, Winterhalter, *The Taming of the Rew*, POPL 2021).
Tagging a theorem or axiom `h : ∀ xs, lhs = rhs` with `@[rewrite_rule]` makes `lhs ↦ rhs` part of
definitional equality. Here the category and functor laws, among others, are rules, so that many
coherence laws hold by `rfl`. `TTT/Paper/Statements.lean`, the entry point, states the paper's
numbered definitions and results, one declaration each, which the paper links to in the
documentation.

The fork is [FernandoChu/lean4](https://github.com/FernandoChu/lean4), on the branch
[`local-rewrite-rules-TTT`](https://github.com/FernandoChu/lean4/tree/local-rewrite-rules-TTT),
based on Lean v4.36.0-rc2. Its README describes the rules, and
[`src/Lean/RewriteRules.lean`](https://github.com/FernandoChu/lean4/blob/local-rewrite-rules-TTT/src/Lean/RewriteRules.lean)
documents where they fire, which left-hand sides are allowed, and what is not checked
(confluence, termination).

## Files

The development is one library with sources in `TTT/`. Module names and namespaces follow the
folders, with two exceptions: the categories displayed over `Cat` (`ICatLax`, `SplitOpfibLax`, …)
are all in `Displayed`, wherever they are defined, and the comprehension models over `Cat` are in
`ComprehensionCategory.OverCat` (`OverCat.CatModel`, `OverCat.DiscreteModel`, …). Each folder
has a `Readme.lean`, which imports the whole folder, summarizes its files in its module docstring
and restates its main results with `recall`, so that the build checks them.

Displayed and doubly displayed categories are developed in parallel: each has `Basic` and `Total`
files, (op)cartesian morphisms (in `Displayed/{Opfibration,Fibration}/Basic` and
`DoubleDisplayed/Cartesian`), fibrations (`Displayed/{Opfibration,Fibration}`,
`DoubleDisplayed/D2SFib`) and `Straightening` folders.

- `Rules/`: Mathlib's category, functor, bicategory and strict pseudofunctor laws as rewrite rules,
  so that coherence laws hold by `rfl`. Also global unexpanders, so that Mathlib's scoped category
  notation (`≫`, `⥤`, `⋙`, …) is displayed everywhere.
- `Tactic/`: `kernel_exact`, `kernel_rfl'` and `kernel_rfl`, which check definitional equalities
  in the kernel when the elaborator is too slow.
- `Logic/`: the one axiom of the library, `emptyUnique` (uniqueness of empty types, as in the
  paper), which makes discrete categories their own opposites.
- `CategoryTheory/`: discrete categories `discrete' S`, the strictly involutive opposite functor
  `opFunctor'` with the opposite of a discrete category, and the twisted arrow category of
  Example 24.
- `TwoCategory/`: strict 2-categories whose laws are rules, with arrow and slice 2-categories, comma
  objects, strict 2-monads and 2-comonads, and AWFSs. Its main example is the comma AWFS on `Cat`,
  whose coalgebras are the LARIs and whose algebras on `Cat` are the split opfibrations.
- `Displayed/`: displayed categories, (op)fibrations and their straightening–unstraightening
  (`ICatLax ≃ SplitOpfibLax`, `ICatOpLax ≃ SplitFibLax`, `IDisc ≃ DiscOpfibCat`,
  `IProf ≅ DisplayedCat`). Also `DisplayedCat ≃ cod Cat`, and split (op)fibrations as the algebras
  of the comma AWFS.
- `ComprehensionCategory/`: comprehension categories, their CwFs, strict maps and type formers (Σ,
  Π, universes), with the four models over `Cat` (covariant, contravariant, discrete, displayed)
  and the models of fibrations. Its `Model/OverCat/Shared/` and `Applications/` folders hold TTT
  itself: Hom-types, twists, Hom-Intro and Hom-Elim, Σᵒᵖ, `Ā → B` and ◇-Swap, then directed
  univalence, natural transformations as terms, and the Yoneda corollary.
- `DoubleDisplayed/`: doubly displayed categories, their fibrations and fibred equivalences, and
  dependent 2-sided fibrations (D2SFibs). It contains the straightening `DProf ≃ D2SFibStr`
  (Proposition 33) and Street's fibred equivalence of profunctors and two-sided fibrations.
- `Paper/`: the paper's numbered definitions and results as `Paper.definition2`, …,
  `Paper.proposition55`, each with the paper's statement as its type, which the paper links to.
  Also the proof that the context extended by a Hom-type is the twisted arrow category
  (`HomContexts`).

## Building

Build the fork's branch and link it in elan as the toolchain `rewrite-v4.36.0-rc2`, which
`lean-toolchain` names:

```sh
elan toolchain link rewrite-v4.36.0-rc2 <path-to-fork>/build/release/stage1
lake build   # only compiles the Mathlib modules these files import
```

Mathlib is a git dependency, pinned to its `v4.36.0-rc2` tag, the release the fork is based on,
and cloned by Lake into `.lake/packages/`. Its cache (`lake exe cache get`) is built with the
official compiler and doesn't apply to the fork, so Mathlib is compiled locally, and `lake build`
compiles only the modules the library imports. Run any `lake update` with
`MATHLIB_NO_CACHE_ON_UPDATE=1`: otherwise Mathlib's update hook asks you to run
`lake exe cache get` (it does not fetch the cache itself, as the toolchain name
`rewrite-v4.36.0-rc2` is not Lean's version), which should not be done. After rebuilding the
toolchain with a new commit, Lake recompiles the imported Mathlib modules.

## Documentation

The documentation is generated by [doc-gen4](https://github.com/leanprover/doc-gen4) from the
project `docbuild/`, with a fork: the branch
[`keep-whitespace-v4.36.0-rc2`](https://github.com/FernandoChu/doc-gen4/tree/keep-whitespace-v4.36.0-rc2)
of `FernandoChu/doc-gen4`, the tag `v4.36.0-rc2` with two commits. The first keeps the line breaks
of the pretty-printer next to linked tokens (`×'`, `=`, …), which doc-gen4 turns into spaces; the
second lays out declaration types as the pretty-printer does, with their subterms inline rather
than as boxes, which drift to the right and leave gaps. It runs on the same toolchain and shares the
packages of the library (`packagesDir = "../.lake/packages"`), so Mathlib is neither cloned nor
built again:

```sh
lake build                       # the library first
cd docbuild && lake build TTT:docs
python3 -m http.server -d .lake/build/doc   # browse at http://localhost:8000
```

doc-gen4 is an executable with C dependencies, which Lake compiles with `cc` and links with the
flags of the toolchain: a fork built with clang and lld passes `-fuse-ld=lld`, so `ld.lld` has to
be on the `PATH`.

Besides the library, doc-gen4 documents every module it imports, from Mathlib and Lean's core:
about 3700 pages, 360 MB. It documents the `roots` of the library in `lakefile.toml`, its top
`Readme`s, and what they import.
The site in `docbuild/.lake/build/doc` is static and can be published as is, for instance to GitHub
Pages; it has to be served over HTTP, not opened as files. The source links point to the commit
the documentation is built from, so build it from a commit that is pushed. The paper links to
declarations as `<docs>/find/?pattern=Paper.proposition35#doc`.

After a `lake update` of the library, run `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update TTT` in
`docbuild/`; to move doc-gen4 to a new toolchain, rebase the two commits of the fork onto its new
tag, name the branch in `docbuild/lakefile.toml` and run
`MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4` there.
