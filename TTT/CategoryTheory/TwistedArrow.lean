import Rules.Category

/-!
# The twisted arrow category

The twisted arrow category `TwistedArrow C` of a category `C` has as objects the morphisms
`f : a ⟶ b` of `C`, and as morphisms `(a, b, f) ⟶ (a', b', f')` the pairs `α : a' ⟶ a` and
`β : b ⟶ b'` with `α ≫ f ≫ β = f'`: `f'` factors through `f`, which is precomposed with a morphism
into its domain and postcomposed with one out of its codomain. Composition composes the two
components, the first in the opposite order.

With the category laws as rules (`Rules.Category`), the equations of the identities and composites
hold by `rfl` and congruence, and the category laws by `rfl`.
-/

universe v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- **The twisted arrow category** of `C`: its objects are the morphisms `f : a ⟶ b` of `C`. -/
structure TwistedArrow where
  /-- The domain `a`. -/
  dom : C
  /-- The codomain `b`. -/
  cod : C
  /-- The morphism `f : a ⟶ b`. -/
  hom : dom ⟶ cod

namespace TwistedArrow

variable {C}

/-- A morphism `(a, b, f) ⟶ (a', b', f')` of the twisted arrow category: morphisms `α : a' ⟶ a`
and `β : b ⟶ b'` with `α ≫ f ≫ β = f'`. -/
@[ext]
structure Hom (X Y : TwistedArrow C) where
  /-- The morphism `α : a' ⟶ a` into the domain. -/
  left : Y.dom ⟶ X.dom
  /-- The morphism `β : b ⟶ b'` out of the codomain. -/
  right : X.cod ⟶ Y.cod
  /-- The square: `α ≫ f ≫ β = f'`. -/
  w : left ≫ X.hom ≫ right = Y.hom

/-- **The twisted arrow category**: the identity is `(𝟙, 𝟙)`, and `(α', β') ∘ (α, β)` is
`(α' ≫ α, β ≫ β')`. -/
instance category : Category (TwistedArrow C) where
  Hom := Hom
  id X := ⟨𝟙 X.dom, 𝟙 X.cod, rfl⟩
  comp F G := ⟨G.left ≫ F.left, F.right ≫ G.right,
    (congrArg (fun t => G.left ≫ t ≫ G.right) F.w).trans G.w⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Morphisms of the twisted arrow category are determined by their two components. -/
@[ext]
theorem hom_ext {X Y : TwistedArrow C} {F G : X ⟶ Y} (hl : F.left = G.left)
    (hr : F.right = G.right) : F = G :=
  Hom.ext hl hr

end TwistedArrow

end CategoryTheory
