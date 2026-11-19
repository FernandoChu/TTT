import ComprehensionCategory.Model.OverCat.Shared.Hom
import ComprehensionCategory.Model.OverCat.Shared.Twist
import ComprehensionCategory.Model.OverCat.Maps.DiscreteToCat
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.Hom
import Tactic.KernelTactic

/-!
# The context extensions by Hom-types

The paper's Example 18 and Proposition 31: extending a context by the Hom-type gives the twisted
arrow category, and by its twist the arrow category. In both, the Hom-type is `Hom[A]`, a type of
the discrete model regarded as a type of the category model (`homFunctor A`, which is its image by
the inclusion of the discrete model, by `rfl`: `forget_hom`). As in the library, it takes its
contravariant variable last: its context is `Γ ▹ b : A ▹ a : Aᵒᵖ`.

## Example 18: the twisted arrow category

A type in the empty context `⋄` is a category `K` (`closedTy K`, the constant type). The context
`⋄ ▹ b : K ▹ a : Kᵒᵖ ▹ f : Hom_K(a, b)` (`homCtx K`) has the triples `(b, a, f : a ⟶ b)` as
objects, and as morphisms `(b, a, f) ⟶ (b', a', f')` the triples `(β, α, e)` with `β : b ⟶ b'`,
`α : a' ⟶ a` and `e : α ≫ f ≫ β = f'`. So it is **the twisted arrow category of `K`**, which is
the category of elements of the hom-functor `Kᵒᵖ × K ⥤ Type` (`twistedArrowIso`). The paper writes
the variables in the other order, `a : Kᵒᵖ ▹ b : K`, which is immaterial in the empty context.

## Proposition 31: the arrow category

For a type `A` in context `Γ`, the twist of the Hom-type, `Γ ▹ b : A ▹ a : A ⊢ Hom_A(ā, b)`, is a
type of the displayed model (`Shared/Twist`), and the context extension by it is the total category
of `twistDisp (homFunctor A)` (`ext_twist`). Its objects are the tuples `(γ, b, a, f : a ⟶ b)`,
and its morphisms `(γ, b, a, f) ⟶ (γ', b', a', f')` the tuples `(φ, β, α, e)` with `φ : γ ⟶ γ'`,
`β : A φ b ⟶ b'`, `α : A φ a ⟶ a'` and `e : A φ f ≫ β = α ≫ f'`. So it is **`Γ ▹ A^→`**, the
context extension by the type `A^→ : γ ↦ A(γ)^→` of the arrow categories of the values of `A`
(`arrowTy`, `twistHomIso`), and under this isomorphism the projection to `Γ ▹ b : A ▹ a : A` is
fibrewise `⟨cod, dom⟩` (`codDom`, `twistHomIso_hom_codDom`).

The equations of the morphisms, in the discrete categories of the Hom-types, are extracted once for
variable morphisms (`homCtx_w`, `twistHomCtx_w`), and the functor laws and the isomorphisms are
checked in the kernel, which identifies the components of these structures but not the structures
directly.
-/

universe u

namespace Papers.TTT

open CategoryTheory Displayed ComprehensionCategory OverCat CatModel Opfibration.Straightening

open scoped Displayed

/-- The Hom-type of the category model is that of the discrete model, included in it. -/
theorem forget_hom {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ) :
    forgetComprehensionMap.toPre.obj Hom[A] = homFunctor A :=
  rfl

/-! ## Example 18: the twisted arrow category -/

section TwistedArrow

/-- The empty context `⋄`, the category with one object. -/
abbrev ctx₀ : Cat.{u, u} :=
  discrete' PUnit.{u + 1}

variable (K : Cat.{u, u})

/-- The category `K`, as a type in the empty context. -/
abbrev closedTy : ICatLax.{u, u}.Ty ctx₀ :=
  constTy ctx₀ K

/-- The context `b : K ▹ a : Kᵒᵖ ▹ f : Hom_K(a, b)`. -/
abbrev homCtx : Cat.{u, u} :=
  ctx₀ ▹ closedTy K ▹ ((closedTy K)⦃𝐩 (closedTy K)⦄)ᵒᵖ ▹ homFunctor (closedTy K)

variable {K} in
/-- A morphism `(β, α, e) : (b, a, f) ⟶ (b', a', f')` of the context, with `α : a' ⟶ a` and
`β : b ⟶ b'`, makes the square `α ≫ f ≫ β = f'` commute. -/
theorem homCtx_w {X Y : homCtx K} (F : X ⟶ Y) :
    @CategoryStruct.comp K _ _ _ _ F.base.fiber
      (@CategoryStruct.comp K _ _ _ _ X.2 F.base.base.fiber) = Y.2 :=
  PLift.down (ULift.down F.fiber)

/-- The context `b : K ▹ a : Kᵒᵖ ▹ f : Hom_K(a, b)` to the twisted arrow category:
`(b, a, f) ↦ f`. -/
def twistedArrowTo : homCtx K ⥤ (Functor.hom K).Elements where
  obj X := Functor.elementsMk _ (Opposite.op X.1.2, X.1.1.2) X.2
  map F := ⟨(Quiver.Hom.op F.base.fiber, F.base.base.fiber), homCtx_w F⟩
  map_id _ := Functor.Elements.Hom.ext (by kernel_rfl')
  map_comp _ _ := Functor.Elements.Hom.ext (by kernel_rfl')

/-- The twisted arrow category to the context `b : K ▹ a : Kᵒᵖ ▹ f : Hom_K(a, b)`. -/
def twistedArrowFrom : (Functor.hom K).Elements ⥤ homCtx K where
  obj X := ⟨⟨⟨PUnit.unit, X.obj.2⟩, X.obj.1.unop⟩, X.val⟩
  map F := ⟨⟨⟨𝟙 _, F.hom.2⟩, F.hom.1.unop⟩, ⟨⟨F.map_val⟩⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Example 18**: the context `b : K ▹ a : Kᵒᵖ ▹ f : Hom_K(a, b)` is the twisted arrow category
of `K`, the category of elements of its hom-functor. -/
def twistedArrowIso : homCtx K ≅ Cat.of (Functor.hom K).Elements where
  hom := (twistedArrowTo K).toCatHom
  inv := (twistedArrowFrom K).toCatHom
  hom_inv_id := by kernel_rfl'
  inv_hom_id := by kernel_rfl'

end TwistedArrow

/-! ## Proposition 31: the arrow category -/

section Arrow

variable {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ)

/-- **The arrow categories of the values of `A`**, `A^→ : γ ↦ A(γ)^→`, a type of the category
model. -/
def arrowTy : ICatLax.{u, u}.Ty Γ where
  obj γ := Cat.of (Arrow (A.obj γ))
  map f := (A.map f).toFunctor.mapArrow.toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibrewise `⟨cod, dom⟩ : Γ ▹ A^→ ⥤ Γ ▹ b : A ▹ a : A`, `(γ, f : a ⟶ b) ↦ (γ, b, a)`. -/
def codDomFunctor : (Γ ▹ arrowTy A : Cat.{u, u}) ⥤ (Γ ▹ A ▹ A⦃𝐩 A⦄ : Cat.{u, u}) where
  obj X := ⟨⟨X.1, X.2.right⟩, X.2.left⟩
  map F := ⟨⟨F.base, F.fiber.right⟩, F.fiber.left⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibrewise `⟨cod, dom⟩`, as a morphism of contexts. -/
abbrev codDom : (Γ ▹ arrowTy A : Cat.{u, u}) ⟶ Γ ▹ A ▹ A⦃𝐩 A⦄ :=
  (codDomFunctor A).toCatHom

/-- The context of the twisted Hom-type, `Γ ▹ b : A ▹ a : A ▹ f : Hom_A(ā, b)`, the total
category of `twistDisp (homFunctor A)`. -/
abbrev twistHomCtx : Cat.{u, u} :=
  Cat.of (twistDisp (homFunctor A)).Total

variable {A} in
/-- A morphism `(φ, β, α, e) : (γ, b, a, f) ⟶ (γ', b', a', f')` of the context of the twisted
Hom-type makes the square `A φ f ≫ β = α ≫ f'` commute. -/
theorem twistHomCtx_w {X Y : twistHomCtx A} (F : X ⟶ Y) :
    @CategoryStruct.comp (A.obj Y.1.1.1) _ _ _ _ F.base.fiber Y.2 =
      @CategoryStruct.comp (A.obj Y.1.1.1) _ _ _ _ ((A.map F.base.base.base).toFunctor.map X.2)
        F.base.base.fiber :=
  (PLift.down (ULift.down F.fiber)).symm

/-- The context of the twisted Hom-type to `Γ ▹ A^→`: `(γ, b, a, f) ↦ (γ, f)`. -/
def twistHomTo : twistHomCtx A ⥤ (Γ ▹ arrowTy A : Cat.{u, u}) where
  obj X := ⟨X.1.1.1, Arrow.mk X.2⟩
  map F := ⟨F.base.base.base, Arrow.homMk F.base.fiber F.base.base.fiber (twistHomCtx_w F)⟩
  map_id _ := by kernel_rfl'
  map_comp _ _ := by kernel_rfl'

/-- `Γ ▹ A^→` to the context of the twisted Hom-type: `(γ, f : a ⟶ b) ↦ (γ, b, a, f)`. -/
def twistHomFrom : (Γ ▹ arrowTy A : Cat.{u, u}) ⥤ twistHomCtx A where
  obj X := ⟨⟨⟨X.1, X.2.right⟩, X.2.left⟩, X.2.hom⟩
  map F := ⟨⟨⟨F.base, F.fiber.right⟩, F.fiber.left⟩, ⟨⟨F.fiber.w.symm⟩⟩⟩
  map_id _ := by kernel_rfl'
  map_comp _ _ := by kernel_rfl'

/-- **Proposition 31**: the context `Γ ▹ b : A ▹ a : A ▹ f : Hom_A(ā, b)` of the twisted Hom-type is
`Γ ▹ A^→`. -/
def twistHomIso : ((Γ ▹ A ▹ A⦃𝐩 A⦄) ▹ twist (homFunctor A) : Cat.{u, u}) ≅ Γ ▹ arrowTy A where
  hom := (twistHomTo A).toCatHom
  inv := (twistHomFrom A).toCatHom
  hom_inv_id := by kernel_rfl'
  inv_hom_id := by kernel_rfl'

/-- **Under this isomorphism, the projection to `Γ ▹ b : A ▹ a : A` is fibrewise
`⟨cod, dom⟩`.** -/
theorem twistHomIso_hom_codDom :
    (twistHomIso A).hom ≫ codDom A = 𝐩 (twist (homFunctor A)) := by
  kernel_rfl'

end Arrow

end Papers.TTT
