import ComprehensionCategory.Model.OverCat.Shared.Hom
import ComprehensionCategory.Model.OverCat.Shared.Twist
import Mathlib.CategoryTheory.Comma.Arrow
import Tactic.KernelTactic

/-!
# The context of the twisted Hom-type is the arrow category

The paper's Proposition 31 (`prop:twist-hom`). For a type `A` in context `Γ`, the twist of the
Hom-type, `Γ ▹ b : A ▹ a : A ⊢ Hom_A(ā, b)`, is a type of the displayed model (`Shared/Twist`), and
the context extension by it is the total category of `twistDisp (homFunctor A)` (`ext_twist`). Its
objects are the tuples `(γ, b, a, f : a ⟶ b)`, and its morphisms
`(γ, b, a, f) ⟶ (γ', b', a', f')` the tuples `(φ, β, α, e)` with `φ : γ ⟶ γ'`, `β : A φ b ⟶ b'`,
`α : A φ a ⟶ a'` and `e : A φ f ≫ β = α ≫ f'`. So it is **`Γ ▹ A^→`**, the context extension by
the type `A^→ : γ ↦ A(γ)^→` of the arrow categories of the values of `A` (`arrowTy`,
`twistHomIso`), and under this isomorphism the projection to `Γ ▹ b : A ▹ a : A` is fibrewise
`⟨cod, dom⟩` (`codDom`, `twistHomIso_hom_codDom`). Hom-Intro is defined through it
(`Shared/HomIntro`).

The equations of the morphisms, in the discrete categories of the Hom-types, are extracted once for
variable morphisms (`twistHomCtx_w`), and the functor laws and the isomorphism are checked in the
kernel, which identifies the components of these structures but not the structures directly.
-/

universe u

namespace ComprehensionCategory.OverCat

open CategoryTheory Displayed CatModel Displayed.Opfibration.Straightening

open scoped Displayed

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

/-- The inverse of the isomorphism lies over `⟨cod, dom⟩`: it sends the arrows `f : a ⟶ b` of
`A γ` to points of the context over `(γ, b, a)`. -/
theorem twistHomIso_inv_proj :
    (twistHomIso A).inv ≫ 𝐩 (twist (homFunctor A)) = codDom A :=
  (Iso.inv_comp_eq _).mpr (twistHomIso_hom_codDom A).symm

end ComprehensionCategory.OverCat
