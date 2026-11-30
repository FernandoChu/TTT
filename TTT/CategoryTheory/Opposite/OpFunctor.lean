import Mathlib.CategoryTheory.Category.Cat.Op

/-!
# The strictly involutive opposite of a category

`opFunctor' : Cat ⥤ Cat` sends a category to its opposite, and `opFunctor' ⋙ opFunctor' = 𝟭 Cat`
holds by `rfl` (`opFunctor'_comp_opFunctor'`). Mathlib's `Cat.opFunctor` is involutive only up to
isomorphism (`Cat.opFunctorInvolutive`): `Cᵒᵖᵒᵖ` is the type `Opposite (Opposite C)`, not `C`. So
`opFunctor'.obj C` is instead the opposite category structure on the type of `C` itself
(`opCategory'`), with the morphisms `y ⟶ x` of `C` as morphisms from `x` to `y`. Its double
opposite is `C` by eta for structures and functions, and so is that of a functor. It is naturally
isomorphic to `Cat.opFunctor`, by `op` and `unop` (`opFunctor'Iso`). `Op' A` is the opposite of a
category `A` given by its type and instance, `@Cat.of A (opCategory' _)`.

This file imports no rewrite rules, and must not. With the category laws as rules, the laws of
`opCategory'` cannot be checked: in `𝟙 x ≫ f`, composed in the structure being defined, the rule
`Category.id_comp` is selected but does not match, as the structure is not of the form
`Category.toCategoryStruct _`, and the composite is then not unfolded, in the elaborator or the
kernel. Once defined, composites in `opCategory' c` are composites in
`Category.toCategoryStruct (opCategory' c)`, on which the rules apply.
-/

universe v u

namespace CategoryTheory

/-- The opposite category structure on the type `C` itself: a morphism from `x` to `y` is a
morphism `y ⟶ x` of `c`. Unlike the category `Cᵒᵖ`, its double opposite is `c` definitionally. -/
@[instance_reducible]
def opCategory' {C : Type u} (c : Category.{v} C) : Category.{v} C where
  Hom x y := y ⟶ x
  id x := 𝟙 x
  comp f g := g ≫ f
  id_comp := Category.comp_id
  comp_id := Category.id_comp
  assoc f g h := (Category.assoc h g f).symm

/-- **The opposite functor** `Cat ⥤ Cat`, sending a category to the opposite structure on its
objects, and a functor to the functor with the same components. -/
def opFunctor' : Cat.{v, u} ⥤ Cat.{v, u} where
  obj C := @Cat.of C (opCategory' (Cat.str C))
  map F := Cat.Hom.ofFunctor
    { obj X := F.toFunctor.obj X
      map f := F.toFunctor.map f
      map_id X := F.toFunctor.map_id X
      map_comp f g := F.toFunctor.map_comp g f }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The opposite `opFunctor'.obj (Cat.of A)` of a category `A`, on the objects of `A`, whose
morphisms `a ⟶ a'` are the morphisms `a' ⟶ a` of `A`. It is stated with `Cat.of` rather than
`opFunctor'.obj`, to which it is equal by `rfl` (`Op'_eq`), so that instance search sees that its
objects are those of `A`. -/
abbrev Op' (A : Type u) [c : Category.{v} A] : Cat.{v, u} :=
  @Cat.of A (opCategory' c)

/-- `Op' A` is the opposite `opFunctor'.obj (Cat.of A)`. -/
theorem Op'_eq (A : Type u) [Category.{v} A] : Op' A = opFunctor'.obj (Cat.of A) :=
  rfl

/-- A functor `F : Op' C ⥤ B` applied to a morphism `f : a ⟶ a'` of `C`, which is a morphism
`a' ⟶ a` of `Op' C`. Its functor laws on the identities and composites of `C` are rules on this
dedicated constant (`Rules/OpFunctor`), rather than on `Functor.map`, which would also see the
categories that are their own opposites definitionally, such as those on `PUnit`. -/
def Functor.mapOp {C : Type u} [Category.{v} C] {B : Type*} [Category B] (F : Op' C ⥤ B)
    {a a' : C} (f : a ⟶ a') : F.obj a' ⟶ F.obj a :=
  F.map (X := a') (Y := a) f

/-- **A functor out of `Op' C`** from its action `map f : obj a' ⟶ obj a` on the morphisms
`f : a ⟶ a'` of `C`, with its laws stated with the identities and composites of `C`. In the laws
of the functor, `map` is applied to those of `Op' C`, which are definitionally those of `C`; as
`map` is a variable here, no rule rewrites either side before they are compared, whereas for a
concrete `map` the kernel would rewrite the side stated with the identities of `C` first. -/
@[implicit_reducible]
def Functor.mkOp {C : Type u} [Category.{v} C] {B : Type*} [Category B] (obj : C → B)
    (map : ∀ {a a' : C}, (a ⟶ a') → (obj a' ⟶ obj a))
    (map_id : ∀ a : C, map (𝟙 a) = 𝟙 (obj a))
    (map_comp : ∀ {a a' a'' : C} (f : a ⟶ a') (g : a' ⟶ a''), map (f ≫ g) = map g ≫ map f) :
    Op' C ⥤ B where
  obj := obj
  map {x y} f := map (a := y) (a' := x) f
  map_id a := map_id a
  map_comp f g := map_comp g f

/-- **The opposite functor is involutive on the nose.** -/
theorem opFunctor'_comp_opFunctor' : opFunctor'.{v, u} ⋙ opFunctor' = 𝟭 _ :=
  rfl

/-- The opposite of `C` is Mathlib's `Cᵒᵖ`: `x ↦ op x`, with inverse `unop`. The two composites are
identities by eta for `Opposite`. -/
def opFunctor'ObjIso (C : Cat.{v, u}) : opFunctor'.obj C ≅ Cat.opFunctor.obj C where
  hom := Cat.Hom.ofFunctor
    { obj X := Opposite.op X
      map f := Quiver.Hom.op f
      map_id _ := rfl
      map_comp _ _ := rfl }
  inv := Cat.Hom.ofFunctor
    { obj X := Opposite.unop X
      map f := Quiver.Hom.unop f
      map_id _ := rfl
      map_comp _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **The opposite functor is Mathlib's `Cat.opFunctor`**, up to a natural isomorphism. -/
def opFunctor'Iso : opFunctor'.{v, u} ≅ Cat.opFunctor :=
  NatIso.ofComponents opFunctor'ObjIso fun _ => rfl

end CategoryTheory
