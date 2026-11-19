import TwoCategory.Factorization.SplitFib.AWFS
import TwoCategory.Factorization.SplitOpfib.Cat

/-!
# The dual comma AWFS on `Cat`

The dual of `TwoCategory.Factorization.SplitOpfib.Cat`. `Cat.{u, u}` has comma objects, Mathlib's
comma categories (`Cat.hasCommas`), so the dual comma factorization is an AWFS on it
(`Cat.splitFibAWFS`): a functor `f : A ⥤ B` factors through the comma category
`B/f = Comma (𝟭 B) f`, whose objects are the triples `(b, a, β : b ⟶ f a)`, as

* `L'f : A ⥤ B/f`, `a ↦ (f a, a, 𝟙)`, and
* `R'f : B/f ⥤ B`, `(b, a, β) ↦ b`,

and a square `m = (u, v) : f ⟶ g` acts on comma categories by
`commaMap m : (b, a, β) ↦ (v b, u a, v β)`. These hold by `rfl`, on objects and on morphisms. The
`R'`-algebras are the split fibrations (`Displayed/Fibration/RAlgebra`).
-/

open CategoryTheory Bicategory

universe u

namespace CategoryTheory.TwoCategory

/-- **The AWFS of split fibrations on `Cat`**, the dual comma AWFS, whose `R'`-algebras are the
split fibrations (`Displayed.Fibration.RAlgebraEquiv`). -/
abbrev Cat.splitFibAWFS : AWFS Cat.{u, u} :=
  TwoCategory.splitFibAWFS Cat.{u, u}

namespace SplitFib

variable (f : Arr Cat.{u, u})

/-- The comma object `B/f` is the comma category `Comma (𝟭 B) f`. -/
theorem commaObj_eq : commaObj f = Cat.of (Comma (𝟭 f.cod) f.hom.toFunctor) :=
  rfl

/-- `L'f` on objects: `a ↦ (f a, a, 𝟙)`. -/
@[simp]
theorem lMap_obj (a : f.dom) : (lMap f).toFunctor.obj a = ⟨f.hom.toFunctor.obj a, a, 𝟙 _⟩ :=
  rfl

/-- The leg `R'f : B/f ⥤ B`, `(b, a, β) ↦ b`. -/
@[simp]
theorem cone_left_obj (x : Comma (𝟭 f.cod) f.hom.toFunctor) :
    (cone f).left.toFunctor.obj x = x.left :=
  rfl

/-- The leg `q'_f : B/f ⥤ A`, `(b, a, β) ↦ a`. -/
@[simp]
theorem cone_right_obj (x : Comma (𝟭 f.cod) f.hom.toFunctor) :
    (cone f).right.toFunctor.obj x = x.right :=
  rfl

/-- The universal 2-cell `ν'_f`, `(b, a, β) ↦ β`. -/
@[simp]
theorem cone_hom_app (x : Comma (𝟭 f.cod) f.hom.toFunctor) :
    (cone f).hom.toNatTrans.app x = x.hom :=
  rfl

variable {f} {g : Arr Cat.{u, u}} (m : f ⟶ g)

/-- `commaMap (u, v)` on objects, first component: `(b, a, β) ↦ v b`. -/
@[simp]
theorem commaMap_obj_left (x : Comma (𝟭 f.cod) f.hom.toFunctor) :
    ((commaMap m).toFunctor.obj x).left = m.right.toFunctor.obj x.left :=
  rfl

/-- `commaMap (u, v)` on objects, second component: `(b, a, β) ↦ u a`. -/
@[simp]
theorem commaMap_obj_right (x : Comma (𝟭 f.cod) f.hom.toFunctor) :
    ((commaMap m).toFunctor.obj x).right = m.left.toFunctor.obj x.right :=
  rfl

end SplitFib

end CategoryTheory.TwoCategory
