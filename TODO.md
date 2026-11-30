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

1. [x] **Docs build.** `docbuild/` requires `TTT` by path and doc-gen4 at `v4.36.0-rc2`, shares
   `.lake/packages`, and `lake build TTT:docs` there generates the site in
   `docbuild/.lake/build/doc` (see `README.md`). The library's `roots` are its top `Readme`s, so
   that doc-gen4 finds its modules. doc-gen4 cannot compute the equations of 8 definitions
   (`homDiscAtRefl`, `funAppOf`, `reflAt`, `toCoslice`, …), which time out under the rules; their
   pages have no equations.
   - [x] Published at https://fernandochu.github.io/TTT/, from the branch `gh-pages`, a single
     commit of `docbuild/.lake/build/doc` with a `.nojekyll`. There is no CI, since the stock Lean
     actions cannot build with the fork: to update it, rebuild locally and replace that commit.
2. [ ] **The paper's `\leandocs`** is the placeholder `https://example.org/shrewlib-docs`: set it
   to `https://fernandochu.github.io/TTT`. Commit the Nov 30 renumbering of `main.tex`.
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
Notations and macros do not occur in terms either, so a file that only declares them can look
unused while it is not (`OverCat/Cat/Extension`), and a rule is counted as used as soon as its head
is reached, so a file whose rules are on common heads can look used while it is not
(`Factorization/SplitOpfib/Algebras`).

When removing, update the `Readme`s, their `recall`s and `README.md`, and rebuild everything.

### A. Files with nothing reachable: removed

13 files and about 1750 lines are gone; `lake build` passes, `Paper/` is unchanged, the paper's 41
`\leanref`s resolve, and the `Paper.*` declarations use only `propext`, `Quot.sound`,
`Classical.choice` and `emptyUnique`.

- [x] `Rules/Opposite`.
- [x] Unit types: `ComprehensionCategory/TypeFormers/Unit`, the `TypeFormers/Unit` of the four
  models (`Cat`, `CatOp`, `Discrete`, `Displayed`), and the `PreservesUnit` theorems of the three
  files of `OverCat/Maps/`. The paper has no unit types (Proposition 16 is about Σ-types only).
- [x] `OverCat/Maps/SmallToCat` and `OverCat/Maps/Unstraighten`.
- [x] `Displayed/Fibration/Codomain`, and with it `isPullback_extMap` and `isPullback_q`
  (`ComprehensionCategory/Basic`) and `homElimCtx_isPullback` (`OverCat/Shared/HomElim`).
- [x] `TwoCategory/Adjunction`, `TwoCategory/Monad/LaxIdempotent` and
  `TwoCategory/Factorization/SplitFib/Cat`. With them went `Factorization/SplitOpfib/Algebras`
  (`rLaxIdempotent`, `rAlgEquiv`, the split reflections and `ralgEquiv`, which nothing else used),
  `ColaxIdempotent.coalgEquiv` and `lCoalgEquiv` (`Factorization/SplitOpfib/Coalgebras`).
- Kept: `OverCat/Cat/Extension` and `OverCat/CatOp/Extension`. Their notations `⋉` and `⋉⁻` are
  used by the code of `Term` and `TypeFormers/Sigma`.

### B. Unused parts of needed files, not in the paper: removed

`lake build` passes and the checks of A still hold.

- [x] ◇-Swap keeps only what Proposition 13 uses, `ty_ctx₀_eq` and `compr_swapTy`: the inverse
  `unswapTy`, `swapTyEquiv`, the isomorphism of context extensions `swapExtIso`, `swapTmEquiv` and
  the isomorphism of the fibres `swapFiber` are gone (`OverCat/Shared/EmptySwap`).
- [x] The non-strict comprehension maps `ComprehensionMap` and `PseudoComprehensionMap`, with
  `StrictComprehensionMap.toPseudo` (`ComprehensionCategory/Map`).
- [x] `streetEquiv`, `profEquiv` and the square between them
  (`DoubleDisplayed/D2SFib/TwoSidedEquiv`): Remark 34 uses `streetEquivFibred`.
- [x] `DDCartesianFunctor` (`DoubleDisplayed/Fibration`), and the vertical natural transformations,
  isomorphisms and equivalences of doubly displayed categories, with their reindexing
  (`DoubleDisplayed/Equivalence`, which keeps `EquivalenceOver`).
- [x] The 2-pullbacks `IsPullback`, with pasting a pullback on a comma object (`IsComma.pasteLeft`).
  Nothing else used pullback cones, so `TwoCategory/Limits/Pullback` and `Rules/Pullback` are gone.
- [x] The pseudo-algebras: `TwoCategory/Monad/PseudoAlgebra`.
- [x] The colax idempotent 2-comonads, coreflections and `lColaxIdempotent`, with the 2-cell `ξ_f`
  of `Factorization/SplitOpfib/Coalgebras`. What was left, the laws of 2-comonads as rules, is
  `TwoCategory/Monad/ComonadLaws`.
- [x] The split reflections, `SplitReflection` and `ralgEquiv`, with `Algebras` (see A).

### C. Stated in the proof of Hom-Elim, but not used: keep

The proof says that the comma AWFS on `Cat` has the LARIs as coalgebras and the split
opfibrations as algebras. It uses one direction of each, LARIs to coalgebras (`Arr.Lari.toLCoalg`)
and split opfibrations to algebras (`ralg`). The library has both equivalences, which use nothing
from A or B:

- `lcoalgEquiv : LCoalg B ≃ Σ f : Arr B, f.Lari` (`Factorization/SplitOpfib/Coalgebras`);
- `splitOpfibEquiv`, through `ActData` (`Displayed/Opfibration/RAlgebraEquiv`).
