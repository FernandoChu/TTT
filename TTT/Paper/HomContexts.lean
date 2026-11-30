import ComprehensionCategory.Model.OverCat.Shared.Hom
import ComprehensionCategory.Model.OverCat.Maps.DiscreteToCat
import ComprehensionCategory.Model.OverCat.Shared.EmptySwap
import ComprehensionCategory.CwF
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.Hom
import Tactic.KernelTactic

/-!
# The context extension by a Hom-type

The paper's Example 24: for a type `A` in the empty context, the context
`a : Aᵒᵖ ▹ b : A ▹ f : Hom_A(a, b)` is the twisted arrow category. Proposition 37, that extending by
the twist of the Hom-type gives the arrow category, is in the library (`OverCat/Shared/TwistHom`),
since Hom-Intro is defined through it.

## The Hom-type in the order of the paper

The paper's Hom-type `Hom_A(a, b)` in context `Γ ▹ a : Aᵒᵖ ▹ b : A` is the Hom-type of two terms
(`homAt`, Hom-Form) at the two variables, `a` weakened (`varOp A`) and `b` (`varCo A`), a type of
the discrete model regarded as a type of the category model. It is `Hom[Aᵒᵖ]`, the Hom-type of the
library for `Aᵒᵖ`, whose context `Γ ▹ Aᵒᵖ ▹ ((Aᵒᵖ)⦃𝐩 Aᵒᵖ⦄)ᵒᵖ` is `Γ ▹ Aᵒᵖ ▹ A⦃𝐩 Aᵒᵖ⦄` by `rfl`, and
whose values, the morphisms `b ⟶ a` of `Aᵒᵖ γ`, are the morphisms `a ⟶ b` of `A γ`
(`homAt_vars`). The two are compared componentwise in the kernel, which computes the transport in
`homAt`.

## Example 24: the twisted arrow category

For a category `K`, the context `a : Kᵒᵖ ▹ b : K ▹ f : Hom_K(a, b)`, with `K` the constant type
`closedTy K`, has the triples `(a, b, f : a ⟶ b)` as objects, and as morphisms
`(a, b, f) ⟶ (a', b', f')` the triples `(α, β, e)` with `α : a' ⟶ a`, `β : b ⟶ b'` and
`e : α ≫ f ≫ β = f'`. So it is **the twisted arrow category of `K`**, the category of elements of
the hom-functor `Kᵒᵖ × K ⥤ Type` (`twistedArrowIsoConst`). The equations of the morphisms, in the
discrete categories of the Hom-types, are extracted once for variable morphisms (`homCtxConst_w`),
and the inverse laws are checked in the kernel.

A type `A` in the empty context is the constant type at its value `A ⟨⟩` (`eq_closedTy`), since its
transports, along the identity, are identities, so its context is the twisted arrow category of
`A ⟨⟩` (`twistedArrowIso`), across this equality.
-/

universe u

namespace Paper

open CategoryTheory Displayed ComprehensionCategory OverCat CatModel Opfibration.Straightening

open scoped Displayed

/-! ## The Hom-type in the order of the paper -/

section HomOp

variable {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ)

/-- The variable `a : Aᵒᵖ`, weakened to the context `Γ ▹ a : Aᵒᵖ ▹ b : A`. -/
abbrev varOp : Tm(Γ ▹ Aᵒᵖ ▹ A⦃𝐩 Aᵒᵖ⦄, (A⦃𝐩 Aᵒᵖ⦄⦃𝐩 (A⦃𝐩 Aᵒᵖ⦄)⦄)ᵒᵖ) :=
  (Tm.var Aᵒᵖ)⦃𝐩 (A⦃𝐩 Aᵒᵖ⦄)⦄

/-- The variable `b : A` of the context `Γ ▹ a : Aᵒᵖ ▹ b : A`. -/
abbrev varCo : Tm(Γ ▹ Aᵒᵖ ▹ A⦃𝐩 Aᵒᵖ⦄, A⦃𝐩 Aᵒᵖ⦄⦃𝐩 (A⦃𝐩 Aᵒᵖ⦄)⦄) :=
  Tm.var (A⦃𝐩 Aᵒᵖ⦄)

/-- At each object, the Hom-type of the variables is that of the library for `Aᵒᵖ`: the discrete
category on the morphisms `a ⟶ b`. -/
theorem homAt_vars_obj (X : (Γ ▹ Aᵒᵖ ▹ A⦃𝐩 Aᵒᵖ⦄ : Cat.{u, u})) :
    (homAt (varOp A) (varCo A)).toFunctor.obj X = Hom[Aᵒᵖ].toFunctor.obj X := by
  kernel_rfl'

/-- **The paper's Hom-type `Hom_A(a, b)`** in context `Γ ▹ a : Aᵒᵖ ▹ b : A`, the Hom-type of the
two variables, is the Hom-type `Hom[Aᵒᵖ]` of the library for `Aᵒᵖ`. -/
theorem homAt_vars : homAt (varOp A) (varCo A) = Hom[Aᵒᵖ] :=
  Discrete.Straightening.IDiscOb.ext
    (Functor.hext (fun X => homAt_vars_obj A X) fun _ _ _ => by kernel_rfl')

/-- The context `Γ ▹ a : Aᵒᵖ ▹ b : A ▹ f : Hom_A(a, b)`. -/
abbrev homCtx : Cat.{u, u} :=
  Γ ▹ Aᵒᵖ ▹ A⦃𝐩 Aᵒᵖ⦄ ▹ forgetComprehensionMap.toPre.obj (homAt (varOp A) (varCo A))

end HomOp

/-! ## Example 24: the twisted arrow category -/

section TwistedArrow

variable (K : Cat.{u, u})

/-- The category `K`, as a type in the empty context: the constant type. -/
abbrev closedTy : ICatLax.{u, u}.Ty ctx₀ :=
  constTy ctx₀ K

/-- The context `a : Kᵒᵖ ▹ b : K ▹ f : Hom_K(a, b)`, with the Hom-type of the library for `Kᵒᵖ`. -/
abbrev homCtxConst : Cat.{u, u} :=
  ctx₀ ▹ (closedTy K)ᵒᵖ ▹ (closedTy K)⦃𝐩 (closedTy K)ᵒᵖ⦄ ▹
    forgetComprehensionMap.toPre.obj Hom[(closedTy K)ᵒᵖ]

variable {K} in
/-- A morphism `(α, β, e) : (a, b, f) ⟶ (a', b', f')` of the context, with `α : a' ⟶ a` and
`β : b ⟶ b'`, makes the square `α ≫ f ≫ β = f'` commute. -/
theorem homCtxConst_w {X Y : homCtxConst K} (F : X ⟶ Y) :
    @CategoryStruct.comp K _ _ _ _ F.base.base.fiber
      (@CategoryStruct.comp K _ _ _ _ X.2 F.base.fiber) = Y.2 :=
  PLift.down (ULift.down F.fiber)

/-- The context `a : Kᵒᵖ ▹ b : K ▹ f : Hom_K(a, b)` to the twisted arrow category:
`(a, b, f) ↦ f`. -/
def twistedArrowTo : homCtxConst K ⥤ (Functor.hom K).Elements where
  obj X := Functor.elementsMk _ (Opposite.op X.1.1.2, X.1.2) X.2
  map F := ⟨(Quiver.Hom.op F.base.base.fiber, F.base.fiber), homCtxConst_w F⟩
  map_id _ := Functor.Elements.Hom.ext (by kernel_rfl')
  map_comp _ _ := Functor.Elements.Hom.ext (by kernel_rfl')

/-- The twisted arrow category to the context `a : Kᵒᵖ ▹ b : K ▹ f : Hom_K(a, b)`. -/
def twistedArrowFrom : (Functor.hom K).Elements ⥤ homCtxConst K where
  obj X := ⟨⟨⟨PUnit.unit, X.obj.1.unop⟩, X.obj.2⟩, X.val⟩
  map F := ⟨⟨⟨𝟙 _, F.hom.1.unop⟩, F.hom.2⟩, ⟨⟨F.map_val⟩⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The context `a : Kᵒᵖ ▹ b : K ▹ f : Hom_K(a, b)` is the twisted arrow category of `K`. -/
def twistedArrowIsoConst : homCtxConst K ≅ Cat.of (Functor.hom K).Elements where
  hom := (twistedArrowTo K).toCatHom
  inv := (twistedArrowFrom K).toCatHom
  hom_inv_id := by kernel_rfl'
  inv_hom_id := by kernel_rfl'

/-- **A type in the empty context is the constant type at its value**: its transports, along the
identity of `ctx₀`, are identities. -/
theorem eq_closedTy (A : ICatLax.{u, u}.Ty ctx₀) : A = closedTy (A.obj pt₀) :=
  Functor.hext (fun x => by cases x; rfl) fun x y f => by
    cases x; cases y
    exact map_ctx₀_heq A f

/-- The context `a : Aᵒᵖ ▹ b : A ▹ f : Hom_A(a, b)` of a type `A` in the empty context is that of
the constant type at `A ⟨⟩`, with the Hom-type of the library for its opposite. -/
theorem homCtx_eq (A : ICatLax.{u, u}.Ty ctx₀) : homCtx A = homCtxConst (A.obj pt₀) :=
  (congrArg homCtx (eq_closedTy A)).trans
    (congrArg (fun T => (_ ▹ forgetComprehensionMap.toPre.obj T : Cat.{u, u}))
      (homAt_vars (closedTy (A.obj pt₀))))

/-- **Example 24**: for a type `A` in the empty context, the context
`a : Aᵒᵖ ▹ b : A ▹ f : Hom_A(a, b)` is the twisted arrow category of `A ⟨⟩`, the category of
elements of its hom-functor. -/
def twistedArrowIso (A : ICatLax.{u, u}.Ty ctx₀) :
    homCtx A ≅ Cat.of (Functor.hom (A.obj pt₀)).Elements :=
  eqToIso (homCtx_eq A) ≪≫ twistedArrowIsoConst (A.obj pt₀)

end TwistedArrow

end Paper
