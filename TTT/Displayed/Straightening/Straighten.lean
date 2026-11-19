import Displayed.Straightening.IProf
import Displayed.Displayed.DisplayedCat

/-!
# Straightening of a displayed category

`straighten : VertFunctor DisplayedCat IProf` sends `D` over `A` to the lax normal functor of
its fibres, `op a ↦ D.Fiber a`, with `dispProf D f : D.Fiber a' ⟶ D.Fiber a` the profunctor
`(y, x) ↦ (x ⟶[f] y)` of the morphisms of `D` over `f : a ⟶ a'`, and the displayed composition as
the composition constraint (`dispMul`). A displayed functor over `u` is sent to the transformation
with the same components.

Its normality holds by `rfl`, since the profunctor of the morphisms over `𝟙 a` is the
hom-profunctor of the fiber, Mathlib's `Profunctor.id` (`dispProf_id`), and so does its
functoriality. Its laws hold by `rfl` on the classes of the coends.
-/

universe u v₁ u₁

namespace Displayed.Straightening

open CategoryTheory Bicategory Opposite Displayed

open scoped Displayed

section Straighten

variable {A : Cat.{v₁, u₁}} (D : Displayed.{u, u} A)

/-- The profunctor `D.Fiber a' ⟶ D.Fiber a` of the morphisms over `f : a ⟶ a'`,
`(y, x) ↦ (x ⟶[f] y)`, on which the vertical morphisms act by displayed composition. -/
def dispProf {a a' : A} (f : a ⟶ a') : Profunctor.{u} (D.Fiber a') (D.Fiber a) where
  obj y :=
    { obj x := x.unop ⟶[f] y
      map k := TypeCat.ofHom fun s => k.unop ≫ᵈ s
      map_id _ := rfl
      map_comp _ _ := rfl }
  map k :=
    { app _ := TypeCat.ofHom fun s => s ≫ᵈ k
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Over an identity, `dispProf` is the identity profunctor of the fiber, on the nose. -/
theorem dispProf_id (a : A) : dispProf D (𝟙 a) = Profunctor.id :=
  rfl

/-- The composition constraint `(dispProf D g).comp (dispProf D f) ⟶ dispProf D (f ≫ g)`:
displayed composition, on the class of `(t, s)`. -/
def dispMul {a a' a'' : A} (f : a ⟶ a') (g : a' ⟶ a'') :
    (dispProf D g).comp (dispProf D f) ⟶ dispProf D (f ≫ g) where
  app _ :=
    { app _ := TypeCat.ofHom (Quot.lift (fun t => t.2.2 ≫ᵈ t.2.1) (by
        rintro _ _ ⟨_, _, _⟩; rfl))
      naturality _ _ _ := by
        ext t
        induction t using Quot.ind
        rfl }
  naturality _ _ _ := by
    ext _ t
    induction t using Quot.ind
    rfl

/-- **The straightening of `D`**: the lax normal functor of its fibres. -/
def straightenObj : LaxNormal A where
  obj a := ProfCat.of (D.Fiber a.as.unop)
  map f := dispProf D f.as.unop
  map₂ η := eqToHom (congrArg (fun k => dispProf D k.as.unop) (LocallyDiscrete.eq_of_hom η))
  map₂_id _ := rfl
  map₂_comp η θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    rfl
  mapId _ := 𝟙 _
  mapComp f g := dispMul D g.as.unop f.as.unop
  mapComp_naturality_left η g := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    ext _ _ t
    induction t using Quot.ind
    rfl
  mapComp_naturality_right f _ _ η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    ext _ _ t
    induction t using Quot.ind
    rfl
  map₂_associator f g h := by
    ext _ _ t
    induction t using Quot.ind with
    | mk t => obtain ⟨_, t, _⟩ := t; induction t using Quot.ind; rfl
  map₂_leftUnitor f := by
    apply NatTrans.ext; funext; apply NatTrans.ext; funext; ext
    rfl
  map₂_rightUnitor f := by
    apply NatTrans.ext; funext; apply NatTrans.ext; funext; ext
    rfl
  map_id _ := rfl
  mapId_eq_eqToHom _ := rfl

/-- The composition constraint of `straightenObj D` is displayed composition. -/
theorem straightenObj_mul {a a' a'' : A} {f : a ⟶ a'} {g : a' ⟶ a''} {x : D.Ob a} {y : D.Ob a'}
    {z : D.Ob a''} (s : x ⟶[f] y) (t : y ⟶[g] z) : mul (F := straightenObj D) s t = s ≫ᵈ t :=
  rfl

variable {D}

/-- The straightening of a displayed functor over `u`: the transformation with the same
components. -/
def straightenMap {B : Cat.{v₁, u₁}} {u : A ⟶ B} {E : Displayed.{u, u} B}
    (H : DisplayedCat.Hom u D E) : ReprHom u (straightenObj D) (straightenObj E) where
  obj x := H.obj x
  map s := H.map s

end Straighten

/-- **The straightening functor `straighten : VertFunctor DisplayedCat IProf`.** -/
def straighten : VertFunctor DisplayedCat.{u, u, v₁, u₁} IProf.{u, v₁, u₁} where
  obj D := straightenObj D
  map H := straightenMap H

end Displayed.Straightening
