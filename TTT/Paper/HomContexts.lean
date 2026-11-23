import ComprehensionCategory.Model.OverCat.Shared.Hom
import ComprehensionCategory.Model.OverCat.Maps.DiscreteToCat
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.Hom
import Tactic.KernelTactic

/-!
# The context extension by a Hom-type

The paper's Example 18: extending a context by the Hom-type gives the twisted arrow category. The
Hom-type is `Hom[A]`, a type of the discrete model regarded as a type of the category model
(`homFunctor A`, which is its image by the inclusion of the discrete model, by `rfl`:
`forget_hom`). As in the library, it takes its contravariant variable last: its context is
`Γ ▹ b : A ▹ a : Aᵒᵖ`. Proposition 31, that extending by its twist gives the arrow category, is in
the library (`OverCat/Shared/TwistHom`), since Hom-Intro is defined through it.

## Example 18: the twisted arrow category

A type in the empty context `⋄` is a category `K` (`closedTy K`, the constant type). The context
`⋄ ▹ b : K ▹ a : Kᵒᵖ ▹ f : Hom_K(a, b)` (`homCtx K`) has the triples `(b, a, f : a ⟶ b)` as
objects, and as morphisms `(b, a, f) ⟶ (b', a', f')` the triples `(β, α, e)` with `β : b ⟶ b'`,
`α : a' ⟶ a` and `e : α ≫ f ≫ β = f'`. So it is **the twisted arrow category of `K`**, which is
the category of elements of the hom-functor `Kᵒᵖ × K ⥤ Type` (`twistedArrowIso`). The paper writes
the variables in the other order, `a : Kᵒᵖ ▹ b : K`, which is immaterial in the empty context.

The equations of the morphisms, in the discrete categories of the Hom-types, are extracted once for
variable morphisms (`homCtx_w`), and the functor laws and the isomorphism are checked in the
kernel, which identifies the components of these structures but not the structures directly.
-/

universe u

namespace Paper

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

end Paper
