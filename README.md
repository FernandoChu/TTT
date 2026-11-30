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

- `Rules/`: rules on Mathlib's lemmas: the category and functor laws, locally discrete
  bicategories and strict pseudofunctors; and global unexpanders for Mathlib's scoped category
  notation, which is then displayed where it is not open, as the library's own notation is.
- `Tactic/`: `kernel_exact`, `kernel_rfl'` and `kernel_rfl`, which check definitional equalities in
  the kernel. `kernel_rfl` first makes the implicit arguments of whiskerings canonical and, if
  needed, goes through weak head normal forms.
- `Logic/`: principles about Lean's types that are independent of its axioms: uniqueness of empty
  types (`EmptyUnique`), which holds in the set-theoretic model of Lean, assumed as the axiom
  `emptyUnique`, the one axiom of the library, as in the paper. It makes discrete categories their
  own opposites, and op-Disc a rewrite rule (`ComprehensionCategory/Model/OverCat/Shared/OpDisc`).
- `CategoryTheory/`: constructions on plain categories. `Discrete` has the discrete categories
  `discrete' S`, whose morphisms are the proofs of equalities. `Opposite/` has the opposite functor
  `opFunctor' : Cat ⥤ Cat`, which takes the opposite structure on the same objects, so that
  `opFunctor' ⋙ opFunctor' = 𝟭 Cat` by `rfl`, and the opposite of a discrete category, which is
  the category itself by uniqueness of empty types. `TwistedArrow` has the twisted arrow category,
  which Example 24 of the paper is about.
- `TwoCategory/`: 2-categories (strict bicategories), whose laws are rules, so the coherence laws
  hold by `rfl`. `Basic` has `TwoCategory`, strict pseudofunctors are at the top level, and there
  are four folders: `Constructions/` (the arrow 2-category and strict slices), `Limits/` (comma
  objects), `Monad/` (strict 2-monads and 2-comonads with their (co)algebras, and distributive
  laws) and `Factorization/` (AWFSs, with their chosen fillers, functorial in coalgebras and
  algebras; in `SplitOpfib/`, the comma factorization `f = Lf ≫ Rf` is an AWFS whose
  `L`-coalgebras are the left adjoint right inverses; it is an AWFS on `Cat`, through comma
  categories; in `SplitFib/`, its dual through the comma objects `B/f`).
- `Displayed/`: categories displayed over a category, in six folders: `Displayed/` (displayed
  categories in general), `Opfibration/` (including the unstraightening of functors `A ⥤ Cat`, and
  the equivalence between split opfibration structures and algebras of the comma AWFS on `Cat`, and
  the 2-category of split opfibrations over `A`, with comma objects),
  `Fibration/` (including split fibrations as the algebras of the dual comma AWFS on `Cat`),
  `Straightening/` (straightening–unstraightening for displayed categories, an isomorphism
  `IProf ≅ DisplayedCat` over `Cat`, where `IProf` has the lax normal functors from `Aᵒᵖ` into
  Mathlib's bicategory of profunctors `ProfCat`), `CodCatEquiv/` (the equivalence
  `DisplayedCat ≃ cod Cat` over `Cat`, taking total categories), and `Discrete/` (discrete
  opfibrations, equivalent over `Cat` to the functors into discrete categories).
- `ComprehensionCategory/`: comprehension categories, the categories with families (CwFs) of the
  split ones, their type formers, and models: four models over `Cat` (`Model/OverCat/`), all with
  Σ-types: the category model, with opposite types and Coquand-style universes of its
  types, of the discrete types and of the contravariant types, the contravariant category model of
  functors `Op' Γ ⥤ Cat`, with opposite types, its discrete submodel of functors into discrete
  categories, whose type formers the inclusion preserves strictly, and the displayed category model
  of lax normal functors into profunctors, into which the category model and the contravariant one
  are included by strict maps preserving Σ-types; with the type formers relating
  them, such as the Hom-types of the category model in the discrete model, of two terms or in
  context form, with Hom-Disc for discrete types under the uniqueness of empty types, the twist of
  types of the category model into types of the displayed model, which does nothing along a variable
  of a discrete type (Twist-Disc), the twisted Hom-types, whose context extension is that by the
  arrow categories, their term `refl` through it, and their elimination and computation rules, based
  at a term and stable under substitution, as chosen lifts of the comma AWFS on `Cat`, the Π-types
  of the category model over the contravariant one, whose values are the categories of sections over
  the fibres, the terms of the opposite of a Σ-type, pairs of a term and a term of a twist, and
  those of the twisted function type `Ā → B`, the terms of `B` in context `Γ ▹ a : A`, both
  naturally in `Γ`. In the empty context, the types of the category model and of the contravariant
  one are the same, and their comprehensions agree (◇-Swap). The paper's
  applications use them (`Model/OverCat/Applications/`): directed univalence, a natural isomorphism
  between the function type into a discrete type and the Hom-type of the universe, and its twisted
  form, a natural bijection between the terms of `Ā → B` and of `Hom_U(Ā, B)`, the natural
  transformations as the terms of twisted Hom-types and of discrete types in an extended context,
  the bijection of the lemma before the Yoneda corollary, by Hom-Elim, and the Yoneda corollary,
  through it and the natural transformations as terms in an extended context. The models of
  fibrations, the displayed categories, split (op)fibrations and discrete opfibrations with their
  total categories as comprehension, are full split comprehension categories.
- `DoubleDisplayed/`: categories doubly displayed over a displayed category, their functors,
  equivalences over an equivalence of the bases and fibrations, fibred equivalences (every
  equivalence over the identity is one), and
  dependent 2-sided fibrations with their straightening: an equivalence between dependent
  profunctors over `ICatStr` and D2SFibs over `SplitOpfibStr`, over the
  straightening–unstraightening equivalence `ICatStr ≃ SplitOpfibStr`, a fibred equivalence over
  `ICatStr` as in the paper, and its restriction to one indexed category. Street's split two-sided
  fibrations are the D2SFibs over constant families, and Street's equivalence between them and
  profunctors, fibred over `Cat × Cat`, commutes with the inclusions into dependent profunctors and
  D2SFibs. For given pushforwards, the D2SFibs are the
  split fibrations in the 2-category of split opfibrations, the algebras of the dual comma AWFS.
- `Paper/`: the paper. `Statements.lean` states its numbered definitions and results, in the paper's
  order, each as one declaration named after its number (`Paper.proposition35`), which the paper
  links to in the documentation; those that the library splits into several declarations are bundled
  with `∧`, `×` and `×'`, and their docstrings list the components. `Readme.lean` gives an overview.
  `HomContexts.lean` proves that the context extended by a Hom-type is the twisted arrow category.
  That by its twist it is the arrow category (`twistHomIso`) is in the library, since Hom-Intro is
  defined through it.

## Building

Build the fork's branch and link it in elan as the toolchain `rewrite-v4.36.0-rc2`, which
`lean-toolchain` names:

```sh
elan toolchain link rewrite-v4.36.0-rc2 <path-to-fork>/build/release/stage1
lake build   # only compiles the Mathlib modules these files import
```

Mathlib is a git dependency, pinned to its `v4.36.0-rc2` tag, which the fork is based on, and
cloned by Lake into `.lake/packages/`. Use `MATHLIB_NO_CACHE_ON_UPDATE=1` for any `lake update`. Otherwise Mathlib's hook tries to
fetch its cache, which doesn't apply to the patched compiler. After rebuilding the toolchain with
a new commit, Lake will recompile the imported Mathlib modules.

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
