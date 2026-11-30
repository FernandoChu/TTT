import TwoCategory.Limits.Comma

/-!
# Limits in a 2-category

* `Comma`: comma cones (Mathlib's `Comma (postcomp x f) (postcomp x g)`) and comma objects
  `IsComma s`: precomposing with `s` is an isomorphism of categories `(x ⟶ p) ≅ CommaCone f g x`.
  The induced 1-cells compute by rules. Comma objects are unique up to isomorphism of apexes, and
  in the 2-category `Cat`, `Comma L R` is a comma object, with the universal property by `rfl`.
  `comma_ext` and `comma_ext₂` apply extensionality into chosen comma objects.
-/

universe w v u

open CategoryTheory TwoCategory

/-! ## Main results -/

/-- In `Cat`, the comma category is a comma object. -/
example {A B C : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} C] (L : A ⥤ C)
    (R : B ⥤ C) : IsComma (Comma.commaCone L R) :=
  Comma.isComma L R
