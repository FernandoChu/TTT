import CategoryTheory.Discrete
import CategoryTheory.Opposite.Readme
import CategoryTheory.TwistedArrow

/-!
# Category theory

In this folder are constructions on plain categories that the rest of the library builds on.

* `Discrete`: discrete categories `discrete' S`, whose morphisms are the proofs of equalities,
  and functions between them as functors; morphisms of any `IsDiscrete` category between equal
  objects are `HEq`. The discrete category on one object is terminal in `Cat`. It imports no
  rewrite rules.
* `Opposite/`: the strictly involutive opposite of a category, `opFunctor' : Cat ⥤ Cat`, and the
  opposite of a discrete category, which is the category itself by uniqueness of empty types.
* `TwistedArrow`: the twisted arrow category `TwistedArrow C`, whose objects are the morphisms
  `f : a ⟶ b` of `C`, and whose morphisms `f ⟶ f'` are the pairs `(α, β)` with `α ≫ f ≫ β = f'`.
  It imports the rules of `Rules.Category`, under which its laws hold by `rfl`.
-/
