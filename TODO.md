# TODO: publish the documentation

The library follows *Directed type theory, with a twist* as of `TYPESpostproceedings/main.tex` of
Nov 30. What is left before generating the documentation with doc-gen4 and publishing it, and what
the paper does not need.

## Already fine

- `lake build` passes (2298 jobs), with no `sorry`, `admit` or `noncomputable`. `emptyUnique` is
  the only axiom, and the two `maxHeartbeats` have a comment.
- The paper's 41 `\leanref`s resolve to declarations with docstrings, and so do the 109 names in
  backticks in the docstrings of `Paper.*`, which doc-gen will link.
- doc-gen4 has a tag `v4.36.0-rc2`. It reads the SSH remote and adds the library's `srcDir`
  (`TTT/`) to the source links.

## Before publishing

1. [ ] **Docs build.** There is no `docbuild/` and no CI, and the stock Lean actions cannot build
   with the fork. Add a `docbuild/` project requiring `TTT` by path and doc-gen4 at
   `v4.36.0-rc2`, with the toolchain `rewrite-v4.36.0-rc2`, run `lake build TTT:docs` locally and
   push the output to GitHub Pages. doc-gen4 has not been run on the library yet: the likely risk
   is the generation of equations for definitions that rules rewrite, which `DISABLE_EQUATIONS=1`
   turns off. The documentation also covers every imported Mathlib module, which takes several GB.
2. [ ] **The paper's `\leandocs`** is the placeholder `https://example.org/shrewlib-docs`: set it
   to the Pages URL. Commit the Nov 30 renumbering of `main.tex`.
3. [ ] **Push `main`**, ahead of `origin/main`: the source links point to the commit the
   documentation is built from.
4. [x] **Fork branch.** `README.md` linked to the branch `local-rewrite-rules` of the fork, which
   is not on GitHub: it is `local-rewrite-rules-TTT`. Done, in `CLAUDE.md` too.
5. [x] **Docstrings of the declarations that Definitions 3 and 4 cite**, which had none:
   `FibredModel.discOpfibFullComprehension`, `splitOpfibFullComprehension`,
   `splitFibFullComprehension` and `displayedCatFullComprehension` (`OverCat/Fibred/Basic`), and
   `ICatLax.splitFib`, `ICatOpLax.splitFib`, `IDisc.splitFib` and `IProf.splitFib`.
6. [x] **Two names doc-gen did not link** in the module docstring of `OverCat/Shared/HomElim`:
   `TwoCategory.Cat.splitOpfibAWFS` and `TwoCategory.AWFS.lift` now have the prefix
   `CategoryTheory.`.
7. [x] **Linter warning:** unused section variables in `DispFunctor.map_heq_of_dom`
   (`ComprehensionCategory/Map.lean`), omitted.
8. [x] `LICENSE`: MIT, from SPDX's text.
9. [ ] Delete this file.

Optional:

- 16 numbered items of the paper link to declarations of the library although they have a
  `Paper.*` declaration: Proposition 19 (`hasPi`), Example 24 (`Paper.twistedArrowIso`),
  Definitions 25, 26, 29 and 31, Example 38, Propositions 46 and 47, Lemma 48, Corollary 49 and the
  appendix's 50 to 54. Definition 8 has no `\leanref`. No link is broken, but `CLAUDE.md` says the
  paper links to the `Paper.*` declarations.
- 424 theorems and 45 instances have no docstring, although `CLAUDE.md` asks for one on every
  declaration.

## What the paper does not need

The declarations needed are those reachable from the declarations of `Paper/`, through their types
and values and every rewrite rule whose head is reached (as `CollectAxioms.reachableRewriteRules`
does in the fork). The 15 declarations of the library that the paper links to directly are among
them. The tactics and the rules on Mathlib's lemmas (`Rules/`) do not occur in terms and are needed.

When removing, update the `Readme`s, their `recall`s and `README.md`, and rebuild everything.

### A. Files with nothing reachable (14 files, about 1230 lines): remove

- [ ] `Rules/Opposite`: imported only by `Rules/Readme`, which says that the contravariant model no
  longer uses it.
- [ ] Unit types: `ComprehensionCategory/TypeFormers/Unit` and the `TypeFormers/Unit` of the four
  models (`Cat`, `CatOp`, `Discrete`, `Displayed`). The paper has no unit types (Proposition 16 is
  about Σ-types only).
- [ ] `OverCat/Cat/Extension` and `OverCat/CatOp/Extension`: only the notations `⋉` and `⋉⁻`,
  which no code uses.
- [ ] `OverCat/Maps/SmallToCat` and `OverCat/Maps/Unstraighten`.
- [ ] `Displayed/Fibration/Codomain`.
- [ ] `TwoCategory/Adjunction`, `TwoCategory/Monad/LaxIdempotent` (with `rLaxIdempotent` and
  `rAlgEquiv` in `Factorization/SplitOpfib/Algebras`) and `TwoCategory/Factorization/SplitFib/Cat`.

### B. Unused parts of needed files, not in the paper: remove

- [ ] The isomorphism of the fibres over `ctx₀` in `OverCat/Shared/EmptySwap` (`swapFiber`,
  `swapTyEquiv`, `swapExtIso`, `swapTmEquiv`, `unswapTy`, …), which Proposition 13 no longer uses.
- [ ] The non-strict comprehension maps `ComprehensionMap` and `PseudoComprehensionMap`
  (`ComprehensionCategory/Map`).
- [ ] `streetEquiv` and `profEquiv` (`DoubleDisplayed/D2SFib/TwoSidedEquiv`): Remark 34 uses
  `streetEquivFibred`.
- [ ] `DDCartesianFunctor` (`DoubleDisplayed/Fibration`), and `VertEquivalence` and
  `VertNatTrans` of doubly displayed categories (`DoubleDisplayed/Equivalence`).
- [ ] The 2-pullbacks `IsPullback` (`TwoCategory/Limits/Pullback`).
- [ ] The pseudo-algebras `PseudoAlg` and `NormalPseudoAlg` (`TwoCategory/Monad/PseudoAlgebra`).
- [ ] The colax idempotent 2-comonads and coreflections (`TwoCategory/Monad/ColaxIdempotent`), with
  `lColaxIdempotent` and `lCoalgEquiv` (`Factorization/SplitOpfib/Coalgebras`).
- [ ] The split reflections, `SplitReflection` and `ralgEquiv`
  (`Factorization/SplitOpfib/Algebras`).

### C. Stated in the proof of Hom-Elim, but not used: keep

The proof says that the comma AWFS on `Cat` has the LARIs as coalgebras and the split
opfibrations as algebras. It uses one direction of each, LARIs to coalgebras (`Arr.Lari.toLCoalg`)
and split opfibrations to algebras (`ralg`). The library has both equivalences, which use nothing
from A or B:

- `lcoalgEquiv : LCoalg B ≃ Σ f : Arr B, f.Lari` (`Factorization/SplitOpfib/Coalgebras`);
- `splitOpfibEquiv`, through `ActData` (`Displayed/Opfibration/RAlgebraEquiv`).
