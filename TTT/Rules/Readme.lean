import Rules.Category
import Rules.Functor
import Rules.OpFunctor
import Rules.Bicategory
import Rules.StrictPseudofunctor
import Rules.Notation

/-!
# Rules on Mathlib's lemmas

Rules on Mathlib's lemmas are declared only here, and each file imports only those it needs.

* `Category`: the category laws, `𝟙 x ≫ f ↦ f`, `f ≫ 𝟙 y ↦ f` and right association.
* `Functor`: the functor laws, `F.map (𝟙 x) ↦ 𝟙 (F.obj x)` and `F.map (f ≫ g) ↦ F.map f ≫ F.map g`,
  and the unit laws of composition, `𝟭 C ⋙ F ↦ F` and `F ⋙ 𝟭 D ↦ F`.
* `OpFunctor`: the functor laws for functors out of the strictly involutive opposite `Op' C`,
  applied to the identities and composites of `C` (`Functor.mapOp`).
* `Bicategory`: the laws of locally discrete bicategories and strictly unitary lax functors.
* `StrictPseudofunctor`: the laws of Mathlib's strict pseudofunctors.
* `Notation`: not rules, but global unexpanders for Mathlib's scoped category notation (`≫`, `𝟙`,
  `⥤`, `⋙`, `𝟭`, `◁`, `▷`), so that it is displayed where it is not open, as in the
  documentation. `Rules.Category` imports it.
-/
