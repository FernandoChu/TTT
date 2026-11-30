# TODO: follow the current paper

The formalization follows *Directed type theory, with a twist* as of commit `e2d5ab7` (Nov 19) of
`TYPESpostproceedings/main.tex`. All the mathematics from that version is still there, and none of
the existing statements went wrong. What changed since then is mostly framing (CwFs, a syntax
TTT₀, a soundness statement), one rule restated, one remark removed, and a renumbering of almost
everything after Definition 4.

## How the paper changed and what it means for the Lean

### New items with no Lean counterpart

- **Def 8 (CwFs).** The paper now defines presheaves `Ty_k` and `Tm_k` and states several results
  as natural isomorphisms of them: universes, Π, `Ā → B`, Σᵒᵖ and directed univalence. The Lean has
  all the pieces (`D.Ty Γ`, `Tm(Γ, A)`, `t⦃σ⦄` with `pull_id` and `pull_comp`), but nothing
  packages them as a CwF or as presheaves. Each "natural iso" is currently an `≃` plus separate
  `_pull` lemmas.
- **Def 9 (TTT₀), Prop 10 (soundness of TTT₀), Def 11 ("validates"), Cor 43 (soundness of TTT).**
  TTT₀ is syntax, and the paper says there is no deep embedding. Prop 10 and Cor 43 are semantic,
  though, and Section 8 claims "all the semantic statements" are formalized. Two pieces are
  missing:
  - The variable term exists only for the category model and the contravariant model
    (`CatModel.var`, `CatOpModel.var`), not for an arbitrary comprehension category.
  - Nothing shows that `ctx₀` is terminal.

### Statements that changed

- **Prop 13 (was 10), ◇-Swap.** It is now two rules, ◇-Swap-Ty and ◇-Swap-Tm, and the paper claims
  "the fibres of `TyCat₊` and `TyCat₋` over the terminal category are equal, and χ₊ and χ₋ agree on
  them." In Lean these fibres are `⋆ ⥤ Cat` and `⋆ᵒᵖ ⥤ Cat` (Mathlib's `ᵒᵖ`), which are not equal
  by definition. The Lean currently proves a different, more general statement (`constTy Γ A` has
  the same terms in both models in any context). Either the Lean adds an isomorphism over `ctx₀`
  that commutes with comprehension, or the paper should say "isomorphic". The Lift rules now cover
  the pairs (s,+), (+,d) and (−,d). The generic `StrictComprehensionMap` statements already handle
  all three.
- **Remark 7 (was 5).** It now also merges the old Remark 8 and adds that the covariant model is
  North's Construction 3.3. Only its last sentence, about displayed categories, is formalized. That
  is fine, but `Paper/Readme.lean` should say so.
- **Remark 40 (lax ends)** is gone from the paper. Done: `DoubleDisplayed/D2SFib/LaxEnd.lean`,
  `Paper.remark40` and every mention of lax ends are removed.
- **Hom-Elim proof (now Prop 39).** It now goes through `a₀/A` and its LARI. Commit `bc19092`
  already matches this.
- Other wording changes are already consistent with the Lean: "covariant type" in Props 36, 37, 40
  and 41, `U₊`/`U₋` in Prop 14, and "pseudo-models" in Def 3. The Readme could adopt the term
  "pseudo-models".

### A gap that predates the drift

Def 25 defines the unstraightening as `B ⊳ C := ⟦a : A ⊢ (Σ_{b:Bᵒᵖ} Cᵒᵖ)ᵒᵖ⟧`. The Lean defines
`Unstraightening` directly and never relates it to Σ and op.

## Renumbering

| Old (Lean)              | New (paper)                                                |
| ----------------------- | ---------------------------------------------------------- |
| Def 2, 3, 4             | unchanged                                                  |
| Rem 5 (+ old Rem 8)     | Rem 7                                                      |
| Prop 6 / Def 7          | Prop 5 / Def 6                                             |
| —                       | Def 8, Def 9, Prop 10, Def 11, Notation 12 (new)           |
| Prop 10, 11, 12         | 13, 14, 16                                                 |
| Rem 13                  | Rem 17 (new Rems 15 and 18 comment on the literature)      |
| Prop 14, 15, 17         | 19, 20, 22                                                 |
| Ex 18, Def 19, Def 20   | 23, 24, 25                                                 |
| Def 23, Rem 24, Def 25  | 28, 29, 30                                                 |
| Lem 26                  | 31                                                         |
| Prop 27, Rem 28         | 32, 33 (Prop 32 is a `restatable`)                         |
| Prop 29, 31, Ex 32      | 34, 36, 37                                                 |
| Prop 33–36, Def 37      | 38–41, 42; Cor 43 is new                                   |
| Prop 38, 39             | 44, 45                                                     |
| Rem 40                  | removed                                                    |
| Prop 41, Lem 42, Cor 43 | 46, 47, 48                                                 |
| Appendix 44–49          | 49–54                                                      |

Done: the `Paper.*` declarations, their docstrings and `Paper/Readme.lean` use the new numbers,
and the paper's `\leanref{Paper.…}`s were renamed to match (all of its `\leanref`s resolve).

## Changes to make

1. [x] **Docstrings outside `Paper/` without paper labels or numbers.** Decided: the `Paper.*`
   declarations keep their numbered names (renamed to the new numbers in step 5, with the paper's
   `\leanref`s updated in sync). Library docstrings no longer cite the paper's LaTeX labels
   (`prop:twist-hom`, `internal-nat-pi`, `dunivalence`, …) or its numbers; they describe
   the result or name the Lean declaration (`twistHomIso`, `natPiEquiv`). `Paper/Readme.lean` keeps
   the numbers.
2. [x] **Add CwFs.** `ComprehensionCategory/CwF.lean` defines Dybjer's CwFs (`CwF`) and the CwF
   of a split comprehension category (`Displayed.toCwF`). Its `Ty` and `Tm` are the objects of the
   fibres and `Tm(Γ, A)` by `rfl`, its variable is the generic `Tm.var` (equal to `CatModel.var`
   by `rfl`), and its pairing is `consSec`. Def 8 is recalled as `Paper.definition8`, already
   under its new number. Still open: restate the "natural isomorphism" results as isos of these
   presheaves, or, more cheaply, document that `≃` plus the `_pull` lemma is exactly that
   naturality.
3. [x] **Soundness of TTT₀ (Prop 10).** The generic `Tm.var` is in
   `ComprehensionCategory/CwF.lean`, and `ctx₀ = discrete' PUnit` is terminal in `Cat`
   (`isTerminalDiscrete'PUnit`, `CategoryTheory/Discrete`). `Paper.proposition10` bundles this
   terminality with the four CwFs of Definition 8. `Paper.corollary43`, the soundness of TTT,
   bundles the propositions that validate the rules of Definition 42 (Props 13, 14, 16, 19, 20, 22,
   34, 38, 39, 40 and 41), with contexts in `Cat.{v + 1, v + 1}`.
4. [x] **◇-Swap (Prop 13).** `OverCat/Shared/EmptySwap`: `swapFiber : ICatLax.Fiber ctx₀ ⥤
   ICatOpLax.Fiber ctx₀` is bijective on objects (`swapTyEquiv`) and fully faithful, the context
   extensions are isomorphic over `ctx₀`, naturally (`swapExtIso`), and the terms are the same
   (`swapTmEquiv`). They replace the `constTy` statements in `Paper.proposition13`, which stay in
   the library and are mentioned as a difference. The fibres are isomorphic, not equal: the paper
   could say "isomorphic". `ctx₀` moved from `Paper/HomContexts` to the library.
5. [x] **`Paper/Readme.lean`.** The recalls and bundles are renumbered and in the paper's order
   (Remark 7 after Definition 6, a Section 4 header before Example 37). "Differences from the
   paper" has the new ◇-Swap wording and says that Remark 7 is only partly formalized. "Not
   restated" lists the notations, Defs 9, 11 and 42, Prop 10, Cor 43 and Remarks 15, 17 and 18.
6. [x] **Optional:** prove that `Unstraightening` agrees with `(Σ[Bᵒᵖ] Cᵒᵖ)ᵒᵖ`, matching Def 26 (was
   25) as written. Done: its total category is `A ⊳ (Σ_{b:Bᵒᵖ} Cᵒᵖ)ᵒᵖ`, over `A ⊳ B`
   (`unstraighteningIso`, `OverCat/Shared/OpSigma`), which is `opSigmaIso` at `Bᵒᵖ` and `Cᵒᵖ`.
   The docstring of `Unstraightening` points to it.

## Paper of Nov 30

The paper was revised again (`TYPESpostproceedings/main.tex` of Nov 30). The formalization follows
it:

- A new Notation 23 (omitting the coercions) moves every number from 23 on up by one: Example 24,
  …, Corollary 44, Proposition 45, …, Proposition 55. The `Paper.*` declarations, `Paper/Readme`
  and the paper's `\leanref`s use the new numbers.
- Proposition 13 now says `Ty₊(𝟙) = Ty₋(𝟙)` and that `χ₊` and `χ₋` agree on these types. Both are
  equalities: `ty_ctx₀_eq` and `compr_swapTy`, from `∫⁻ (swapTy A) = ∫ A`
  (`unstraighten_swapTy`, `OverCat/Shared/EmptySwap`). The fibres are no longer part of the
  statement; their isomorphism stays in the library.
- Proposition 16 is now about Σ-types only, so `Paper.proposition16` drops the unit types, which
  stay in the library.
- The figures add Lift-Σ, Lift-op and Lift-Hom, already in Propositions 16, 20 and 22.
