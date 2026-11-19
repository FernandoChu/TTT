import DoubleDisplayed.D2SFib.TwoSided
import DoubleDisplayed.D2SFib.Category
import DoubleDisplayed.D2SFib.Straightening.Fiber

/-!
# Street's equivalence between profunctors and two-sided fibrations

The paper's remark on Street's two-sided fibrations, as a commutative square of equivalences:

```
Prof(A, B) ≃ 2SFib(A, B)
    ≃            ≃
DProf(const_B) ≃ D2SFib(A ⋉ const_B)
```

* `Prof(A, B)` is the category of functors `A × Bᵒᵖ ⥤ Cat` and natural transformations.
* `2SFib(A, B)` is the category `TwoSidedFibCat A B` of split two-sided fibrations in Street's
  sense (`D2SFib/TwoSided`), with the functors over `A × B` preserving the chosen pushforwards and
  pullbacks and their lifts (`TwoSidedFibMap`).
* The bottom row is the straightening of D2SFibs (`straighteningEquiv`) restricted to the fibres
  over `constCat A B` and `∫ (constCat A B)` (`fiberEquiv`).
* The left side precomposes with the isomorphism `prodOpIso : A ⋉ (const_B)ᵒᵖ ≅ A × Bᵒᵖ`
  (`profEquiv`), and the right side sees a two-sided fibration as a D2SFib over
  `∫ (constCat A B)` (`twoSidedEquiv`): the same category, by `ofProd` and `toProd`, with the same
  chosen lifts (`splitD2SFibEquiv`).

**Street's equivalence** `Prof(A, B) ≃ 2SFib(A, B)` is the composite (`streetEquiv`). Its functor is
Street's two-sided Grothendieck construction, `twoSidedUnstraightening`, by `rfl`
(`streetEquiv_functor_obj`), and the square commutes, as an equation of functors
(`streetEquiv_square`). Seeing a D2SFib `C` as a two-sided fibration and back gives `C` with its
chosen lifts, but rebuilds the structures that make them cartesian, which are equal, being unique,
but not definitionally: `ofD2SFib ⋙ toD2SFib = 𝟭` is proved by extensionality
(`ofD2SFib_comp_toD2SFib`).

The fibred version of the remark, over `Cat × Cat`, is in `D2SFib/TwoSidedFibred`.
-/

universe v₃ u₃ v₄ u₄ v₅ u₅ v₁ u₁ v₂ u₂ v₆ u₆ v₇ u₇ v₈ u₈ v₉ u₉

open CategoryTheory Displayed

open scoped Displayed DoubleDisplayed Displayed.Opfibration.Straightening

namespace DoubleDisplayed

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-! ## The category of split two-sided fibrations -/

section Maps

variable {A' : Type u₆} [Category.{v₆} A'] {B' : Type u₇} [Category.{v₇} B']
  {A'' : Type u₈} [Category.{v₈} A''] {B'' : Type u₉} [Category.{v₉} B'']

/-- A functor over `F × G : A × B ⥤ A' × B'` between categories over `A × B` and `A' × B'`
preserving the chosen pushforwards and pullbacks of objects, which are rewrite rules. -/
structure TwoSidedFibMapObj (F : A ⥤ A') (G : B ⥤ B') (E : Displayed.{v₃, u₃} (A × B))
    (E' : Displayed.{v₄, u₄} (A' × B')) [SplitTwoSidedFib E] [SplitTwoSidedFib E'] where
  /-- The action on objects. -/
  obj : ∀ {x : A × B}, E.Ob x → E'.Ob (F.obj x.1, G.obj x.2)
  /-- The action on morphisms. -/
  map : ∀ {x y : A × B} {h : x ⟶ y} {e : E.Ob x} {e' : E.Ob y},
    (e ⟶[h] e') → (obj e ⟶[pairHom (F.map h.1) (G.map h.2)] obj e')
  map_id : ∀ {x : A × B} (e : E.Ob x), map (𝟙ᵈ e) = 𝟙ᵈ (obj e) := by intros; rfl
  map_comp : ∀ {x y z : A × B} {h : x ⟶ y} {k : y ⟶ z} {e : E.Ob x} {e' : E.Ob y}
    {e'' : E.Ob z} (φ : e ⟶[h] e') (ψ : e' ⟶[k] e''), map (φ ≫ᵈ ψ) = map φ ≫ᵈ map ψ := by
    intros; rfl
  /-- Preserves the chosen pushforwards. -/
  obj_push : ∀ {a a' : A} (α : a ⟶ a') {b : B} (e : E.Ob (a, b)),
    obj (TwoSidedFib.push α e) = TwoSidedFib.push (F.map α) (obj e) := by intros; rfl
  /-- Preserves the chosen pullbacks. -/
  obj_pull : ∀ {a : A} {b b' : B} (β : b ⟶ b') (e : E.Ob (a, b')),
    obj (TwoSidedFib.pull β e) = TwoSidedFib.pull (G.map β) (obj e) := by intros; rfl

attribute [rewrite_rule] TwoSidedFibMapObj.map_id TwoSidedFibMapObj.map_comp
  TwoSidedFibMapObj.obj_push TwoSidedFibMapObj.obj_pull

/-- **A map of split two-sided fibrations over `F × G`**: a functor over `F × G` preserving the
chosen lifts. As for `D2SFibMap`, the preservation of the chosen objects is in a separate
structure, whose rules type the preservation of the chosen lifts. Over the identities of `A` and
`B`, these are the morphisms of `TwoSidedFibCat A B`. -/
structure TwoSidedFibMap (F : A ⥤ A') (G : B ⥤ B') (E : Displayed.{v₃, u₃} (A × B))
    (E' : Displayed.{v₄, u₄} (A' × B')) [SplitTwoSidedFib E] [SplitTwoSidedFib E'] where
  /-- The underlying functor, preserving the chosen objects. -/
  toObj : TwoSidedFibMapObj F G E E'
  /-- Preserves the chosen lifts of the morphisms of `A`. -/
  map_pushLift : ∀ {a a' : A} (α : a ⟶ a') {b : B} (e : E.Ob (a, b)),
    toObj.map (TwoSidedFib.pushLift α e) = TwoSidedFib.pushLift (F.map α) (toObj.obj e) := by
    intros; rfl
  /-- Preserves the chosen lifts of the morphisms of `B`. -/
  map_pullLift : ∀ {a : A} {b b' : B} (β : b ⟶ b') (e : E.Ob (a, b')),
    toObj.map (TwoSidedFib.pullLift β e) = TwoSidedFib.pullLift (G.map β) (toObj.obj e) := by
    intros; rfl

attribute [rewrite_rule] TwoSidedFibMap.map_pushLift TwoSidedFibMap.map_pullLift

namespace TwoSidedFibMap

/-- The identity map of a split two-sided fibration, over the identities. -/
protected def id (E : Displayed.{v₃, u₃} (A × B)) [SplitTwoSidedFib E] :
    TwoSidedFibMap (𝟭 A) (𝟭 B) E E where
  toObj := { obj := fun e => e, map := fun φ => φ }

/-- The composite of maps of split two-sided fibrations, over the composites. -/
def comp {F : A ⥤ A'} {G : B ⥤ B'} {F' : A' ⥤ A''} {G' : B' ⥤ B''}
    {E : Displayed.{v₃, u₃} (A × B)} {E' : Displayed.{v₄, u₄} (A' × B')}
    {E'' : Displayed.{v₅, u₅} (A'' × B'')} [SplitTwoSidedFib E] [SplitTwoSidedFib E']
    [SplitTwoSidedFib E''] (Φ : TwoSidedFibMap F G E E') (Ψ : TwoSidedFibMap F' G' E' E'') :
    TwoSidedFibMap (F ⋙ F') (G ⋙ G') E E'' where
  toObj :=
    { obj := fun e => Ψ.toObj.obj (Φ.toObj.obj e)
      map := fun φ => Ψ.toObj.map (Φ.toObj.map φ) }

/-- Maps of split two-sided fibrations are determined by their actions on objects and
morphisms. -/
theorem ext {F : A ⥤ A'} {G : B ⥤ B'} {E : Displayed.{v₃, u₃} (A × B)}
    {E' : Displayed.{v₄, u₄} (A' × B')} [SplitTwoSidedFib E] [SplitTwoSidedFib E']
    {Φ Ψ : TwoSidedFibMap F G E E'}
    (hobj : ∀ {x : A × B} (e : E.Ob x), Φ.toObj.obj e = Ψ.toObj.obj e)
    (hmap : ∀ {x y : A × B} {h : x ⟶ y} {e : E.Ob x} {e' : E.Ob y} (φ : e ⟶[h] e'),
      Φ.toObj.map φ ≍ Ψ.toObj.map φ) : Φ = Ψ := by
  obtain ⟨⟨obj, map, _, _, _, _⟩, _, _⟩ := Φ
  obtain ⟨⟨obj', map', _, _, _, _⟩, _, _⟩ := Ψ
  obtain rfl : @obj = @obj' := by
    funext x e
    exact hobj e
  obtain rfl : @map = @map' := by
    funext x y h e e' φ
    exact eq_of_heq (hmap φ)
  rfl

end TwoSidedFibMap

end Maps

variable (A B) in
/-- **The category `2SFib(A, B)` of split two-sided fibrations**, bundled: a category over `A × B`
with a split two-sided fibration structure. Its morphisms are the maps of split two-sided
fibrations, and its laws hold by `rfl`. -/
structure TwoSidedFibCat where
  /-- The underlying category over `A × B`. -/
  E : Displayed.{v₃, u₃} (A × B)
  /-- Its split two-sided fibration structure. -/
  [str : SplitTwoSidedFib E]

attribute [instance] TwoSidedFibCat.str

instance : Category (TwoSidedFibCat.{v₃, u₃} A B) where
  Hom E E' := TwoSidedFibMap (𝟭 A) (𝟭 B) E.E E'.E
  id E := TwoSidedFibMap.id E.E
  comp Φ Ψ := Φ.comp Ψ
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-! ## Two-sided fibrations are D2SFibs over constant families -/

/-- The split two-sided fibration of a split D2SFib `C` over `∫ (constCat A B)`, on `toProd C`. -/
@[instance_reducible]
def splitTwoSidedToProd (C : DoubleDisplayed.{v₃, u₃} (∫ (constCat A B))) [SplitD2SFib C] :
    SplitTwoSidedFib (toProd C) :=
  splitTwoSidedOfD2SFib (E := toProd C) (d := (inferInstance : SplitD2SFib C))

attribute [local instance] splitD2SFibOfTwoSided splitTwoSidedToProd

variable (A B)

/-- A split two-sided fibration as a split D2SFib over `∫ (constCat A B)`, by `ofProd`, and a map
of two-sided fibrations as a map of D2SFibs. -/
def toD2SFib : TwoSidedFibCat.{v₃, u₃} A B ⥤ D2SFibCat.{v₃, u₃} (∫ (constCat A B)) where
  obj E := ⟨ofProd E.E⟩
  map Φ :=
    { toObj :=
        { obj := fun e => Φ.toObj.obj e
          map := fun θ => Φ.toObj.map θ
          map_id := fun e => Φ.toObj.map_id e
          map_comp := fun θ θ' => Φ.toObj.map_comp θ θ'
          obj_pull := fun β e => Φ.toObj.obj_pull β e
          obj_push := fun α _ e => Φ.toObj.obj_push α e }
      map_pullLift := fun β e => Φ.map_pullLift β e
      map_pushLift := fun α _ e => Φ.map_pushLift α e }

/-- A split D2SFib over `∫ (constCat A B)` as a split two-sided fibration, by `toProd`, and a map of
D2SFibs as a map of two-sided fibrations. -/
def ofD2SFib : D2SFibCat.{v₃, u₃} (∫ (constCat A B)) ⥤ TwoSidedFibCat.{v₃, u₃} A B where
  obj C := ⟨toProd C.C⟩
  map Φ :=
    { toObj :=
        { obj := fun e => Φ.toObj.obj e
          map := fun θ => Φ.toObj.map θ
          map_id := fun e => Φ.toObj.map_id e
          map_comp := fun θ θ' => Φ.toObj.map_comp θ θ'
          obj_push := fun α _ e => Φ.toObj.obj_push α e
          obj_pull := fun β e => Φ.toObj.obj_pull β e }
      map_pushLift := fun α _ e => Φ.map_pushLift α e
      map_pullLift := fun β e => Φ.map_pullLift β e }

/-- **Split two-sided fibrations are split D2SFibs over constant families**, as categories: the
same categories with the same chosen lifts. The unit and counit are identities on objects and
morphisms, between structures with the same chosen lifts, whose cartesian structures are equal but
not definitionally. -/
def twoSidedEquiv : TwoSidedFibCat.{v₃, u₃} A B ≌ D2SFibCat.{v₃, u₃} (∫ (constCat A B)) where
  functor := toD2SFib A B
  inverse := ofD2SFib A B
  unitIso := NatIso.ofComponents (fun E =>
    { hom := { toObj := { obj := fun e => e, map := fun φ => φ } }
      inv := { toObj := { obj := fun e => e, map := fun φ => φ } }
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl
  counitIso := NatIso.ofComponents (fun C =>
    { hom := { toObj := { obj := fun c => c, map := fun θ => θ } }
      inv := { toObj := { obj := fun c => c, map := fun θ => θ } }
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl
  functor_unitIso_comp _ := rfl

/-! ## Profunctors are dependent profunctors over constant families -/

/-- **Profunctors are the dependent profunctors over `constCat A B`**, by precomposition with
`prodOpIso`, whose composites are identities by `rfl`. -/
def profEquiv :
    (A × Bᵒᵖ ⥤ Cat.{v₃, u₃}) ≌ ((∫ (constCat A B ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) where
  functor := (Functor.whiskeringLeft _ _ _).obj (prodOpIso A B).hom.toFunctor
  inverse := (Functor.whiskeringLeft _ _ _).obj (prodOpIso A B).inv.toFunctor
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  functor_unitIso_comp _ := rfl

/-! ## Street's equivalence -/

/-- **Street's equivalence between profunctors and split two-sided fibrations**, the composite of
`profEquiv`, the straightening of D2SFibs over `constCat A B` and `twoSidedEquiv`. -/
def streetEquiv : (A × Bᵒᵖ ⥤ Cat.{v₃, u₃}) ≌ TwoSidedFibCat.{v₃, u₃} A B :=
  (profEquiv A B).trans ((D2SFib.Straightening.fiberEquiv (constCat A B)).trans
    (twoSidedEquiv A B).symm)

/-- The functor of Street's equivalence is Street's two-sided Grothendieck construction. -/
theorem streetEquiv_functor_obj (P : A × Bᵒᵖ ⥤ Cat.{v₃, u₃}) :
    ((streetEquiv A B).functor.obj P).E = twoSidedUnstraightening P :=
  rfl

/-- Morphisms of `D2SFibCat` between equal D2SFibs are heterogeneously equal when their doubly
displayed functors are. -/
theorem d2sFibCat_hom_hext {E₁ E₂ E₁' E₂' : D2SFibCat.{v₃, u₃} (∫ (constCat A B))}
    (hE : E₁ = E₂) (hE' : E₁' = E₂') {Φ : E₁ ⟶ E₁'} {Ψ : E₂ ⟶ E₂'}
    (h : D2SFibMap.toDDFunctor Φ ≍ D2SFibMap.toDDFunctor Ψ) : Φ ≍ Ψ := by
  subst hE hE'
  exact heq_of_eq (D2SFibMap.ext (eq_of_heq h))

/-- A split D2SFib over `∫ (constCat A B)`, seen as a two-sided fibration and back, is itself: the
same category, and the same chosen lifts, whose cartesian structures are unique. -/
theorem toD2SFib_obj_ofD2SFib_obj (C : D2SFibCat.{v₃, u₃} (∫ (constCat A B))) :
    (toD2SFib A B).obj ((ofD2SFib A B).obj C) = C :=
  D2SFibCat.ext rfl (heq_of_eq (SplitD2SFib.ext (D2SFib.ext rfl HEq.rfl rfl HEq.rfl)))

/-- **Seeing a split D2SFib over `∫ (constCat A B)` as a two-sided fibration and back is the
identity**, on the nose. -/
theorem ofD2SFib_comp_toD2SFib : ofD2SFib A B ⋙ toD2SFib A B = 𝟭 _ :=
  Functor.hext (toD2SFib_obj_ofD2SFib_obj A B) fun C C' _ =>
    d2sFibCat_hom_hext A B (toD2SFib_obj_ofD2SFib_obj A B C)
      (toD2SFib_obj_ofD2SFib_obj A B C') HEq.rfl

/-- **The square of the remark commutes**: Street's equivalence followed by the inclusion of
two-sided fibrations into D2SFibs is the inclusion of profunctors into dependent profunctors
followed by the straightening of D2SFibs over `constCat A B`. -/
theorem streetEquiv_square :
    (streetEquiv A B).functor ⋙ (twoSidedEquiv A B).functor =
      (profEquiv A B).functor ⋙ (D2SFib.Straightening.fiberEquiv (constCat A B)).functor :=
  congrArg (((profEquiv A B).functor ⋙
    (D2SFib.Straightening.fiberEquiv (constCat A B)).functor) ⋙ ·) (ofD2SFib_comp_toD2SFib A B)

end DoubleDisplayed
