import ComprehensionCategory.Model.OverCat.Shared.Hom
import ComprehensionCategory.Model.OverCat.Shared.TwistHom
import ComprehensionCategory.Model.OverCat.Cat.TermRules
import ComprehensionCategory.Model.OverCat.Displayed.Term

/-!
# Hom-introduction

For a type `A` of the category model in context `Γ`, twisting its Hom-type makes it a type of the
displayed model that depends covariantly on both of its variables, so that it can be substituted
along the diagonal, and along a term `a₀` of `A` in both variables, where the identities are a
term of it:

```
         Γ ⊢ A type
  ----------------------------------- Hom-Form
    Γ ▹ b : A ▹ a : Aᵒᵖ ⊢ Homₐ(a, b) type
  ----------------------------------- Twist
    Γ ▹ b : A ▹ a : A ⊢ Homₐ(ā, b) type
  ----------------------------------- Subst
    Γ ▹ a : A ⊢ Homₐ(ā, a) type

    Γ ⊢ A type      Γ ⊢ a₀ : A
  ----------------------------------- Hom-Intro
    Γ ⊢ refl_a₀ : Homₐ(ā₀, a₀)
```

* Twist: `Hom[A]` lives in context `Γ ▹ A ▹ (A⦃𝐩 A⦄)ᵒᵖ`, with its contravariant variable last, so
  its underlying type `homFunctor A` of the category model has a twist, a type of the displayed
  model in context `Γ ▹ A ▹ A⦃𝐩 A⦄` (`Shared/Twist.lean`).
* Subst: its substitution along the diagonal `diag A : Γ ▹ A ⟶ Γ ▹ A ▹ A⦃𝐩 A⦄` is the displayed
  type `twistedHom A` in context `Γ ▹ A` (`twistedHom_eq`). Concretely, `twistedHom A` is the
  straightening of the displayed category `twistedHomDisp A` over `Γ ▹ A` whose objects over
  `(γ, a)` are the endomorphisms `e : a ⟶ a` of `A γ`, and whose morphisms over
  `(θ, α) : (γ, a) ⟶ (γ', a')`, with `α : A θ a ⟶ a'`, from `e` to `e'` are the proofs of
  `A θ e ≫ α = α ≫ e'`.
* Hom-Intro: for a term `Γ ⊢ a₀ : A`, the type `Homₐ(ā₀, a₀)` is the twist of the Hom-type
  substituted along `[a₀/a] : Γ ▹ b : A ⟶ Γ ▹ b : A ▹ a : A`, the section `(a₀⦃𝐩 A⦄).sec` of `a₀`
  weakened to `Γ ▹ A`, and then along `[a₀/b]`, the section of `a₀`. Its terms are the morphisms
  `Γ ⟶ Γ ▹ b : A ▹ a : A ▹ f : Homₐ(ā, b)` over `⟨a₀, a₀⟩`, the composite of the two sections
  (`Tm.liftEquiv`). As in the paper, `reflAt a₀` is the term of `r : γ ↦ (γ, 𝟙 (a₀ γ))`, the
  section of `Γ ▹ A^→` of the identities of the values of `a₀` (`idArrow`), sent to that context
  by the isomorphism `Γ ▹ A^→ ≅ Γ ▹ b : A ▹ a : A ▹ f : Homₐ(ā, b)` of Proposition 31
  (`twistHomIso`, `Shared/TwistHom`), which lies over `⟨a₀, a₀⟩` since the projection is
  `⟨cod, dom⟩` there (`reflLift`). Its type is a substitution along the sections of terms, so
  that it extends the section of `a₀` to the substitution `[a₀/b, refl_a₀/f]` of Hom-elimination
  (`Shared/HomElim`) with no transport.

The term of a morphism over `⟨a₀, a₀⟩` is its factorization through the pullback square of the
substitution along `⟨a₀, a₀⟩`, through the equivalences of the comprehension of the displayed
model, which the kernel reduces only slowly and the elaborator not in practice. So Hom-Intro
computes by a rule,
`reflAt_eq_ofSection`, oriented towards the section `γ ↦ 𝟙 (a₀ γ)` of the twisted Hom-type
reindexed along the sections of `a₀`, through which every morphism `θ` goes to the proof of
`A θ (𝟙 (a₀ γ)) ≫ a₀ θ = a₀ θ ≫ 𝟙 (a₀ γ')`, by `rfl`. It is proved before it is declared, from
the injectivity of `Tm.liftEquiv`: the two terms have the same extension, componentwise by `rfl` in
the kernel. It is keyed on `reflAt`, so it is tried on nothing else, and the constructions from
`reflAt a₀`, as Hom-elimination, see the section of identities.

Hom-Intro is stable under substitution: `refl_a₀⦃σ⦄` is `refl` of `a₀⦃σ⦄` (`reflAt_pull`). Its type
is stable too (`reflAtTy_pull`), by `rfl` in the kernel, though the elaborator does not find it
out. This equality is a rule, oriented towards the type at the substituted term and declared
after the composition of substitutions, with the same head, so that `reflAt_pull` needs no
transport.

The values `a₀ γ : A γ` are those of the section `Tm.toSection a₀`, and the section of the weakened
term computes, by the rules of `OverCat/Cat/TermRules`, which this file imports.
-/

universe u

namespace ComprehensionCategory.OverCat

open CategoryTheory Displayed Displayed.Opfibration.Straightening Displayed.Discrete CatModel

open scoped Displayed

variable {Γ : Cat.{u, u}}

/-- The displayed category of the twisted Hom-type of `A`, over `Γ ▹ A`: the twist of its Hom-type,
reindexed along the diagonal. Its objects over `(γ, a)` are the endomorphisms of `a`. -/
def twistedHomDisp (A : ICatLax.{u, u}.Ty Γ) :
    Displayed.{u, u} (Γ ▹ A : Cat.{u, u}) :=
  DisplayedCat.pull (diag A) (twistDisp (homFunctor A))

/-- **The twisted Hom-type of `A`**, `Γ ▹ a : A ⊢ Homₐ(ā, a)`, a type of the displayed model. -/
def twistedHom (A : ICatLax.{u, u}.Ty Γ) : Straightening.IProf.{u, u, u}.Ty (Γ ▹ A) :=
  Straightening.straightenObj (twistedHomDisp A)

/-- **The twisted Hom-type is derivable**: it is the twist of the Hom-type of `A`, substituted along
the diagonal. -/
theorem twistedHom_eq (A : ICatLax.{u, u}.Ty Γ) :
    twistedHom A = (twist (homFunctor A))⦃diag A⦄ :=
  (DisplayedModel.straightenObj_pull (diag A) (twistDisp (homFunctor A))).symm

variable {A : ICatLax.{u, u}.Ty Γ}

/-- **The identities of the values of `a₀`**, `γ ↦ 𝟙 (a₀ γ)`, a term of `A^→`. Its section is the
functor `r : Γ ⥤ Γ ▹ A^→`, `γ ↦ (γ, 𝟙 (a₀ γ))`, of the paper's proof of Hom-Intro. -/
def idArrow (a₀ : Tm(Γ, A)) : Tm(Γ, arrowTy A) :=
  tmMk (A := arrowTy A) (fun γ => Arrow.mk (𝟙 ((Tm.toSection a₀).obj γ)))
    (fun f => Arrow.homMk ((Tm.toSection a₀).map f) ((Tm.toSection a₀).map f) rfl)
    (fun _ => by kernel_rfl') (fun _ _ => by kernel_rfl')

/-- `r` lies over `⟨a₀, a₀⟩ : Γ ⟶ Γ ▹ b : A ▹ a : A`, the section of `a₀` followed by `[a₀/a]`:
the codomain and the domain of `𝟙 (a₀ γ)` are `a₀ γ`. -/
theorem idArrow_codDom (a₀ : Tm(Γ, A)) :
    (idArrow a₀).sec ≫ codDom A = a₀.sec ≫ (a₀⦃𝐩 A⦄).sec := by
  kernel_rfl'

/-- The point `γ ↦ (γ, a₀ γ, a₀ γ, 𝟙)` of the context `Γ ▹ b : A ▹ a : A ▹ f : Homₐ(ā, b)`: `r`
followed by the inverse of the isomorphism of Proposition 31, which lies over `⟨a₀, a₀⟩`. -/
def reflLift (a₀ : Tm(Γ, A)) :
    {s : Γ ⟶ (Γ ▹ A ▹ A⦃𝐩 A⦄) ▹ twist (homFunctor A) //
      s ≫ 𝐩 (twist (homFunctor A)) = a₀.sec ≫ (a₀⦃𝐩 A⦄).sec} :=
  ⟨(idArrow a₀).sec ≫ (twistHomIso A).inv,
    (Category.assoc _ _ _).trans ((congrArg _ (twistHomIso_inv_proj A)).trans (idArrow_codDom a₀))⟩

/-- **Hom-Intro at a term**: for `Γ ⊢ a₀ : A`, the term `Γ ⊢ refl_a₀ : Homₐ(ā₀, a₀)` of the point
`reflLift a₀` over `⟨a₀, a₀⟩`, by the universal property of substitution (`Tm.liftEquiv`), as in
the paper. Its type is the twist of the Hom-type substituted along
`[a₀/a] : Γ ▹ b : A ⟶ Γ ▹ b : A ▹ a : A`, the section of `a₀` weakened to `Γ ▹ A`, and then along
`[a₀/b]`, the section of `a₀`, so that it extends the section of `a₀` with no transport. It
computes by the rule `reflAt_eq_ofSection`. -/
def reflAt (a₀ : Tm(Γ, A)) :
    Tm(Γ, ((twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄)⦃a₀.sec⦄) :=
  (Tm.liftEquiv (a₀.sec ≫ (a₀⦃𝐩 A⦄).sec) (twist (homFunctor A))).symm (reflLift a₀)

/-- **Hom-Intro computes**: `refl_a₀` is the section `γ ↦ 𝟙 (a₀ γ)` of the twisted Hom-type
reindexed along the sections of `a₀`, through which every morphism `θ` goes to the proof of
`A θ (𝟙 (a₀ γ)) ≫ a₀ θ = a₀ θ ≫ 𝟙 (a₀ γ')`, by `rfl`. Both are terms over `⟨a₀, a₀⟩`, and their
extensions are equal componentwise, by `rfl` in the kernel. As a rule, it saves the factorization
through the pullback square of `𝐪`, which the kernel reduces only slowly, from being unfolded:
the constructions from `reflAt a₀` see the section of identities. -/
@[rewrite_rule]
theorem reflAt_eq_ofSection (a₀ : Tm(Γ, A)) :
    reflAt a₀ = DisplayedModel.Tm.ofSectionPull₂ a₀.sec (a₀⦃𝐩 A⦄).sec (twistDisp (homFunctor A))
      { obj := fun γ => 𝟙 ((Tm.toSection a₀).obj γ)
        map := fun _ => ⟨⟨rfl⟩⟩ } :=
  (Tm.liftEquiv (a₀.sec ≫ (a₀⦃𝐩 A⦄).sec) (twist (homFunctor A))).injective
    (((Tm.liftEquiv _ _).apply_symm_apply (reflLift a₀)).trans (Subtype.ext
      (Cat.Hom.ext (Functor.hext (fun _ => by kernel_rfl') fun _ _ _ => by kernel_rfl'))))

/-- **The type `Homₐ(ā₀, a₀)` is stable under substitution**: along `σ`, it is that of `A⦃σ⦄` at
`a₀⦃σ⦄`. It is a rule, so that the substitution of `reflAt a₀` has the type of `reflAt a₀⦃σ⦄`. -/
@[rewrite_rule]
theorem reflAtTy_pull {Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)) :
    (((twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄)⦃a₀.sec⦄)⦃σ⦄ =
      ((twist (homFunctor (A⦃σ⦄)))⦃(a₀⦃σ⦄⦃𝐩 (A⦃σ⦄)⦄).sec⦄)⦃a₀⦃σ⦄.sec⦄ := by
  kernel_rfl'

/-- **Hom-Intro is stable under substitution**: `refl_a₀⦃σ⦄` is `refl` of `a₀⦃σ⦄`. -/
theorem reflAt_pull {Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)) :
    (reflAt a₀)⦃σ⦄ = reflAt a₀⦃σ⦄ :=
  (Tm.pull_unique σ (reflAt a₀) (reflAt a₀⦃σ⦄)
    (Cat.Hom.ext (Functor.hext (fun _ => by kernel_rfl') fun _ _ _ => by kernel_rfl'))).symm

end ComprehensionCategory.OverCat
