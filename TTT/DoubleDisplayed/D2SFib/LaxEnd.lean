import DoubleDisplayed.D2SFib.TwoSided
import Displayed.Displayed.Section
import CategoryTheory.Discrete

/-!
# Lax ends as lifts of the diagonal

For a category `A`, a profunctor `P : A ⋉ Aᵒᵖ ⥤ Cat` is a dependent profunctor over the constant
functor `constCat A A` at `A`: a functor on `(∫ (constCat A A ⋙ opFunctor')).Total`, whose
objects are the pairs `⟨a, b⟩` of objects of `A`, covariant in `a` and contravariant in `b`. Its
unstraightening is a D2SFib over `A ⋉ A = (∫ (constCat A A)).Total`. The paper's remark
`lax-ends`: the category of lifts of the diagonal `δ : A ⥤ A ⋉ A` through the projection of the
unstraightening is the lax end of `P`.

* The diagonal is the section `diag A` of `∫ (constCat A A)`, `a ↦ a`, `f ↦ f`. The lifts of `δ` are
  the sections of the reindexing of `Unstraightening P`, seen over `A ⋉ A`, along `δ`
  (`liftDisp P`): the functors `A ⥤ (A ⋉ A ▶ P)` over `δ` (`Section.equivFunctor`), with the
  vertical natural transformations as morphisms.
* The lax end `LaxEnd P` is the category of families of objects `x a : P(a, a)` with morphisms
  `x f : P(f, a) (x a) ⟶ P(a', f) (x a')` of `P(a', a)` for `f : a ⟶ a'`, unital and compatible with
  composites, `x (f ≫ g) = P(g, a) (x f) ≫ P(a'', f) (x g)`; a morphism is a family of morphisms of
  `P(a, a)` commuting with them. Here `P(f, a)` and `P(a', f)` are `P` along the chosen horizontal
  and vertical morphisms, `hobj`/`hmor` and `vobj`/`vmor` (`Straightening/Unstraighten`).
* **The lifts of the diagonal are the lax end**: an isomorphism of categories
  `(liftDisp P).Section ≅ LaxEnd P`, whose functors keep the components, by `rfl`
  (`liftsIsoLaxEnd`).

When the values of `P` are discrete, its lax end is its end, the families `x a : P(a, a)` with
`P(f, a) (x a) = P(a', f) (x a')` (`laxEndEquivEnd`). For functors `F G : A ⥤ K`, the profunctor
`Hom_K(F-, G-)`, `⟨a, b⟩ ↦ F b ⟶ G a` (`homProf F G`), has discrete values, and its end is the
type of natural transformations `F ⟶ G` (`endHomEquiv`). So the lifts of the diagonal through the
unstraightening of `homProf F G` are the natural transformations `F ⟶ G` (`liftsHomEquiv`), as in
Proposition `internal-nat-hom`, here for the D2SFib rather than in the models.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace DoubleDisplayed.D2SFib.Straightening

open CategoryTheory Displayed DoubleDisplayed DProf Unstraightening

open scoped Displayed DoubleDisplayed Displayed.Opfibration.Straightening

section Diagonal

variable (A : Type u₁) [Category.{v₁} A]

/-- The diagonal `δ : A ⥤ A ⋉ A`, as a section of `∫ (constCat A A)`: `a ↦ a` and `f ↦ f`. -/
def diag : (∫ (constCat A A)).Section where
  obj a := a
  map f := f

end Diagonal

variable {A : Type u₁} [Category.{v₁} A]
  (P : (∫ (constCat A A ⋙ opFunctor')).Total ⥤ Cat.{v₂, u₂})

/-! ## Lifts of the diagonal -/

/-- The category displayed over `A` whose sections are the lifts of the diagonal `δ : A ⥤ A ⋉ A`
through the projection of the unstraightening of `P`: the reindexing of `Unstraightening P`, as a
category displayed over `A ⋉ A`, along `δ`. -/
abbrev liftDisp : Displayed (Cat.of A) :=
  DisplayedCat.pull (diag A).total.toCatHom (Unstraightening P).overTotal

/-! ## The lax end -/

/-- **The lax end of `P : A ⋉ Aᵒᵖ ⥤ Cat`**, on objects: a family of objects `obj a : P(a, a)`, and
for `f : a ⟶ a'` a morphism `map f : P(f, a) (obj a) ⟶ P(a', f) (obj a')` of `P(a', a)`, unital and
compatible with composites. -/
structure LaxEnd where
  /-- The component at `a`, an object of `P(a, a)`. -/
  obj : ∀ a : A, P.obj ((∫ (constCat A A ⋙ opFunctor')).tot (a := a) a)
  /-- The component at `f : a ⟶ a'`, a morphism `P(f, a) (obj a) ⟶ P(a', f) (obj a')`. -/
  map : ∀ {a a' : A} (f : a ⟶ a'), hobj P f a (obj a) ⟶ vobj P (b := a) (b' := a') f (obj a')
  map_id : ∀ a : A, map (𝟙 a) = 𝟙 (obj a)
  map_comp : ∀ {a a' a'' : A} (f : a ⟶ a') (g : a' ⟶ a''),
    map (f ≫ g) = hmor P g a (map f) ≫ vmor P (b := a) (b' := a') f (map g)

namespace LaxEnd

variable {P}

/-- A morphism of the lax end: a family of morphisms `app a : x a ⟶ y a` of `P(a, a)`, commuting
with the components at the morphisms of `A`. -/
@[ext]
structure Hom (x y : LaxEnd P) where
  /-- The component at `a`. -/
  app : ∀ a : A, x.obj a ⟶ y.obj a
  naturality : ∀ {a a' : A} (f : a ⟶ a'),
    x.map f ≫ vmor P (b := a) (b' := a') f (app a') = hmor P f a (app a) ≫ y.map f

/-- The lax end is a category, with the families of morphisms of the `P(a, a)`. -/
instance category : Category (LaxEnd P) where
  Hom := Hom
  id x := ⟨fun a => 𝟙 (x.obj a), fun _ => rfl⟩
  comp {x y z} α β := ⟨fun a => α.app a ≫ β.app a, fun {a a'} f =>
    (congrArg (· ≫ vmor P (b := a) (b' := a') f (β.app a')) (α.naturality f)).trans
      (congrArg (hmor P f a (α.app a) ≫ ·) (β.naturality f))⟩

/-- Objects of the lax end are equal if their components are, those at morphisms
heterogeneously. -/
theorem ext {x y : LaxEnd P} (hobj : x.obj = y.obj)
    (hmap : ∀ {a a' : A} (f : a ⟶ a'), x.map f ≍ y.map f) : x = y := by
  obtain ⟨o, m, _, _⟩ := x
  obtain ⟨o', m', _, _⟩ := y
  dsimp only at hobj hmap
  subst hobj
  obtain rfl : @m = @m' := by
    funext a a' f
    exact eq_of_heq (hmap f)
  rfl

@[ext]
theorem hom_ext {x y : LaxEnd P} {α β : x ⟶ y} (h : ∀ a, α.app a = β.app a) : α = β :=
  Hom.ext (funext h)

end LaxEnd

/-! ## The lifts of the diagonal are the lax end -/

/-- A lift of the diagonal as an object of the lax end: the same components. -/
def Lift.toLaxEnd (S : (liftDisp P).Section) : LaxEnd P where
  obj := S.obj
  map := S.map
  map_id := S.map_id
  map_comp := S.map_comp

/-- An object of the lax end as a lift of the diagonal: the same components. -/
def LaxEnd.toLift (x : LaxEnd P) : (liftDisp P).Section where
  obj := x.obj
  map := x.map
  map_id := x.map_id
  map_comp := x.map_comp

/-- The functor from the lifts of the diagonal to the lax end, keeping the components. -/
def liftsToLaxEnd : (liftDisp P).Section ⥤ LaxEnd P where
  obj S := Lift.toLaxEnd P S
  map α := ⟨α.app, α.naturality⟩

/-- The functor from the lax end to the lifts of the diagonal, keeping the components. -/
def laxEndToLifts : LaxEnd P ⥤ (liftDisp P).Section where
  obj x := x.toLift
  map α := ⟨α.app, α.naturality⟩

/-- **The lifts of the diagonal through the unstraightening of `P` are its lax end**: an
isomorphism of categories, whose functors keep the components. -/
def liftsIsoLaxEnd : Cat.of (liftDisp P).Section ≅ Cat.of (LaxEnd P) where
  hom := (liftsToLaxEnd P).toCatHom
  inv := (laxEndToLifts P).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

/-! ## The end of a profunctor with discrete values -/

/-- **The end of `P`**, for `P` with discrete values: the families `x a : P(a, a)` with
`P(f, a) (x a) = P(a', f) (x a')`. -/
def EndSet : Type _ :=
  { x : ∀ a : A, P.obj ((∫ (constCat A A ⋙ opFunctor')).tot (a := a) a) //
    ∀ {a a' : A} (f : a ⟶ a'), hobj P f a (x a) = vobj P (b := a) (b' := a') f (x a') }

/-- **The lax end of a profunctor with discrete values is its end**: the morphisms `x f` of the
discrete categories `P(a', a)` are the equations of the end, and their laws hold since the
morphisms of discrete categories are unique. -/
def laxEndEquivEnd [∀ x, IsDiscrete (P.obj x)] : LaxEnd P ≃ EndSet P where
  toFun x := ⟨x.obj, fun f => IsDiscrete.eq_of_hom (x.map f)⟩
  invFun x :=
    { obj := x.1
      map f := eqToHom (x.2 f)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  left_inv _ := LaxEnd.ext rfl fun _ => heq_of_eq (Subsingleton.elim _ _)
  right_inv _ := rfl

/-! ## Natural transformations -/

section Hom

variable {K : Type u₂} [Category.{v₂} K] (F G : A ⥤ K)

/-- **The profunctor `Hom_K(F-, G-)`** on `A ⋉ Aᵒᵖ`: `⟨a, b⟩ ↦ F b ⟶ G a`, as a discrete category,
and a morphism `⟨f, β⟩ : ⟨a, b⟩ ⟶ ⟨a', b'⟩`, with `β : b' ⟶ b`, acts by
`u ↦ F β ≫ u ≫ G f`. -/
def homProf : (∫ (constCat A A ⋙ opFunctor')).Total ⥤ Cat.{v₂, v₂} where
  obj x := discrete' (F.obj x.2 ⟶ G.obj x.1)
  map {x y} h := discreteMap' fun u : F.obj x.2 ⟶ G.obj x.1 =>
    (F.map h.fiber ≫ u ≫ G.map h.base : F.obj y.2 ⟶ G.obj y.1)
  map_id x := by
    change discreteMap' (fun u : F.obj x.2 ⟶ G.obj x.1 =>
      F.map (𝟙 (show A from x.2)) ≫ u ≫ G.map (𝟙 x.1)) = _
    rfl
  map_comp _ _ := rfl

instance (x : (∫ (constCat A A ⋙ opFunctor')).Total) : IsDiscrete ((homProf F G).obj x) :=
  isDiscrete_discrete' _

/-- **The end of `Hom_K(F-, G-)` is the type of natural transformations `F ⟶ G`**: its equations
`u_a ≫ G f = F f ≫ u_{a'}` are the naturality squares. -/
def endHomEquiv : EndSet (homProf F G) ≃ (F ⟶ G) where
  toFun x :=
    { app a := x.1 a
      naturality _ _ f := (x.2 f).symm }
  invFun τ := ⟨fun a => τ.app a, fun f => (τ.naturality f).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The lifts of the diagonal through the unstraightening of `Hom_K(F-, G-)` are the natural
transformations `F ⟶ G`**: the lax end of a profunctor with discrete values is its end. -/
def liftsHomEquiv : (liftDisp (homProf F G)).Section ≃ (F ⟶ G) :=
  (⟨Lift.toLaxEnd _, LaxEnd.toLift _, fun _ => rfl, fun _ => rfl⟩ :
      (liftDisp (homProf F G)).Section ≃ LaxEnd (homProf F G)).trans
    ((laxEndEquivEnd _).trans (endHomEquiv F G))

end Hom

end DoubleDisplayed.D2SFib.Straightening
