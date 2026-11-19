import DoubleDisplayed.D2SFib.TwoSidedEquiv
import DoubleDisplayed.D2SFib.Straightening.OverICat

/-!
# Street's equivalence, fibred over `Cat × Cat`

The fibred form of the paper's remark on Street's two-sided fibrations (`D2SFib/TwoSidedEquiv` has
it over one pair `(A, B)`). Its diagram is

```
Prof ──────── ≃ ──────── 2SFib                       over Cat × Cat
 │                         │
 ▼                         ▼
DProf ─────── ≃ ──────── D2SFib                      over ICat
```

* `Prof`, displayed over `Cat × Cat`: over `(A, B)` the profunctors `A × Bᵒᵖ ⥤ Cat`, and over
  `(F, G)` the natural transformations `P ⟶ (F × Gᵒᵖ) ⋙ P'` (`prodOpMap`, whose identities and
  composites are rules).
* `TwoSidedFibStr`, displayed over `Cat × Cat`: over `(A, B)` the split two-sided fibrations, the
  category `TwoSidedFibCat A B`, and over `(F, G)` the maps of two-sided fibrations over `F × G`,
  which preserve the chosen lifts (`TwoSidedFibMap`).
* **Street's equivalence** `streetEquivFibred : Prof ≃ TwoSidedFibStr` over `Cat × Cat`. Its
  functor is the two-sided Grothendieck construction (`streetFunctor`) and its inverse the
  straightening (`streetInverse`). Both go through the D2SFib (un)straightening along
  `constTrans F G`, the strict transformation `constCat A B ⟶ F ⋙ constCat A' B'` with components
  `G`, and through the identification of the maps of two-sided fibrations over `F × G` with the
  maps of D2SFibs over its unstraightening (`TwoSidedFibMap.toD2SFibMap`,
  `D2SFibMap.toTwoSidedFibMap`). The unit and counit are those of the straightening of D2SFibs
  (`D2SFib.Straightening.unitApp`, `counitFiberApp`), and the counit is natural over any
  `(F, G)` by `D2SFib.Straightening.Counit.map_naturality`. These components have their types
  only up to definitional equalities that go through the rules, between the unstraightenings over
  `constCat A B` and over `straightenObj (∫ constCat A B)`, so they are checked in the kernel.
* The inclusions, over `constFunctor : Cat × Cat ⥤ ICat`, `(A, B) ↦ constCat A B`:
  `profIncl : Prof ⥤ DProf`, `P ↦ prodOpIso.hom ⋙ P`, and `twoSidedIncl : 2SFib ⥤ D2SFibICat`,
  `E ↦ ofProd E`, into the D2SFibs indexed by `ICat` as in the paper
  (`D2SFib/Straightening/OverICat`). **The square commutes**, with the unstraightening
  `unstraightenICat` of `straighteningEquivICat`, which lies over the identity of `ICat`, as an
  equation of displayed functors over `constFunctor` (`streetFunctor_comp_twoSidedIncl`): the
  D2SFib structures of the two sides have the same chosen lifts, and their cartesian structures
  are unique.
-/

universe v₃ u₃ v₂ u₂ v₁ u₁

open CategoryTheory Displayed Opfibration.Straightening

open scoped Displayed DoubleDisplayed Displayed.Opfibration.Straightening

namespace DoubleDisplayed

/-! ## Profunctors and two-sided fibrations over `Cat × Cat` -/

section Categories

variable {A A' A'' : Cat.{v₁, u₁}} {B B' B'' : Cat.{v₂, u₂}}

/-- The functor `F × Gᵒᵖ : A × Bᵒᵖ ⥤ A' × B'ᵒᵖ`, along which profunctors are reindexed. Its
identities and composites are rules, as for `DProf.totalMap`. -/
def prodOpMap (F : A ⥤ A') (G : B ⥤ B') : A × Bᵒᵖ ⥤ A' × B'ᵒᵖ :=
  F.prod G.op

@[rewrite_rule]
theorem prodOpMap_id (A : Cat.{v₁, u₁}) (B : Cat.{v₂, u₂}) :
    prodOpMap (𝟙 A : A ⟶ A).toFunctor (𝟙 B : B ⟶ B).toFunctor = 𝟭 _ :=
  rfl

@[rewrite_rule]
theorem prodOpMap_comp (F : A ⟶ A') (F' : A' ⟶ A'') (G : B ⟶ B') (G' : B' ⟶ B'') :
    prodOpMap (F ≫ F').toFunctor (G ≫ G').toFunctor =
      prodOpMap F.toFunctor G.toFunctor ⋙ prodOpMap F'.toFunctor G'.toFunctor :=
  rfl

-- The universes of the fibers only occur in the levels of `Prof` through the `max` of the levels
-- of its objects and morphisms.
set_option linter.checkUnivs false in
/-- **The category `Prof` of profunctors**, displayed over `Cat × Cat`: over `(A, B)`, the functors
`A × Bᵒᵖ ⥤ Cat`, and over `(F, G)`, the natural transformations `P ⟶ (F × Gᵒᵖ) ⋙ P'`. As for
`DProf`, it is reducible, its fibres being the functor categories. -/
abbrev Prof : Displayed (Cat.{v₁, u₁} × Cat.{v₂, u₂}) where
  Ob X := X.1 × X.2ᵒᵖ ⥤ Cat.{v₃, u₃}
  Hom {_ _} FG P P' := P ⟶ prodOpMap FG.1.toFunctor FG.2.toFunctor ⋙ P'
  id P := 𝟙 P
  comp {_ _ _ FG _ _ _ _} κ κ' :=
    κ ≫ Functor.whiskerLeft (prodOpMap FG.1.toFunctor FG.2.toFunctor) κ'
  comp_id _ := NatTrans.ext (funext fun _ => rfl)
  assoc _ _ _ := NatTrans.ext (funext fun _ => rfl)

-- The universes of the fibers only occur in the levels of `TwoSidedFibStr` through the `max` of the
-- levels of its objects and morphisms.
set_option linter.checkUnivs false in
/-- **The category `2SFib` of split two-sided fibrations**, displayed over `Cat × Cat`: over
`(A, B)`, the split two-sided fibrations over `A × B`, and over `(F, G)`, the maps of two-sided
fibrations over `F × G`. Its fibre over `(A, B)` is `TwoSidedFibCat A B`. -/
abbrev TwoSidedFibStr : Displayed (Cat.{v₁, u₁} × Cat.{v₂, u₂}) where
  Ob X := TwoSidedFibCat.{v₃, u₃} X.1 X.2
  Hom {_ _} FG E E' := TwoSidedFibMap FG.1.toFunctor FG.2.toFunctor E.E E'.E
  id E := TwoSidedFibMap.id E.E
  comp Φ Ψ := Φ.comp Ψ

/-- The strict transformation `constCat A B ⟶ F ⋙ constCat A' B'` of functors `F` and `G`, with
components `G`: the action on `ICatStr` of the inclusion of `Cat × Cat`. -/
def constTrans (F : A ⟶ A') (G : B ⟶ B') :
    StrictTrans (constCat A B) (F.toFunctor ⋙ constCat A' B') where
  toObj := { obj := fun x => G.toFunctor.obj x }
  map φ := G.toFunctor.map φ

end Categories

/-! ## Maps of two-sided fibrations as maps of D2SFibs -/

section Maps

variable {A A' : Cat.{v₁, u₁}} {B B' : Cat.{v₂, u₂}} {F : A ⟶ A'} {G : B ⟶ B'}

attribute [local instance] splitD2SFibOfTwoSided splitTwoSidedToProd

/-- A map of split two-sided fibrations over `F × G`, as a map of D2SFibs over the unstraightening
of `constTrans F G`: the same functor. -/
def TwoSidedFibMap.toD2SFibMap {E : Displayed.{v₃, u₃} (A × B)}
    {E' : Displayed.{v₃, u₃} (A' × B')} [SplitTwoSidedFib E] [SplitTwoSidedFib E']
    (Φ : TwoSidedFibMap F.toFunctor G.toFunctor E E') :
    D2SFibMap (StrictTrans.unstraighten (u := F.toFunctor) (constTrans F G)) (ofProd E)
      (ofProd E') where
  toObj :=
    { obj := fun e => Φ.toObj.obj e
      map := fun θ => Φ.toObj.map θ
      map_id := fun e => Φ.toObj.map_id e
      map_comp := fun θ θ' => Φ.toObj.map_comp θ θ'
      obj_pull := fun β e => Φ.toObj.obj_pull β e
      obj_push := fun α _ e => Φ.toObj.obj_push α e }
  map_pullLift := fun β e => Φ.map_pullLift β e
  map_pushLift := fun α _ e => Φ.map_pushLift α e

/-- A map of D2SFibs over the unstraightening of `constTrans F G`, as a map of split two-sided
fibrations over `F × G`: the same functor. -/
def D2SFibMap.toTwoSidedFibMap {C : DoubleDisplayed.{v₃, u₃} (∫ (constCat A B))}
    {C' : DoubleDisplayed.{v₃, u₃} (∫ (constCat A' B'))} [SplitD2SFib C] [SplitD2SFib C']
    (Φ : D2SFibMap (StrictTrans.unstraighten (u := F.toFunctor) (constTrans F G)) C C') :
    TwoSidedFibMap F.toFunctor G.toFunctor (toProd C) (toProd C') where
  toObj :=
    { obj := fun e => Φ.toObj.obj e
      map := fun θ => Φ.toObj.map θ
      map_id := fun e => Φ.toObj.map_id e
      map_comp := fun θ θ' => Φ.toObj.map_comp θ θ'
      obj_push := fun α _ e => Φ.toObj.obj_push α e
      obj_pull := fun β e => Φ.toObj.obj_pull β e }
  map_pushLift := fun α _ e => Φ.map_pushLift α e
  map_pullLift := fun β e => Φ.map_pullLift β e

end Maps

/-! ## Street's equivalence over `Cat × Cat` -/

section Street

variable {X Y : Cat.{v₁, u₁} × Cat.{v₂, u₂}}

attribute [local instance] splitD2SFibOfTwoSided splitTwoSidedToProd

/-- A morphism of profunctors over `(F, G)`, as a morphism of dependent profunctors over
`constTrans F G`, by precomposition with `prodOpIso`. -/
def profDProfHom {FG : X ⟶ Y} {P : Prof.{v₃, u₃, v₂, u₂, v₁, u₁}.Ob X}
    {P' : Prof.{v₃, u₃, v₂, u₂, v₁, u₁}.Ob Y}
    (κ : P ⟶[FG] P') :
    (prodOpIso X.1 X.2).hom.toFunctor ⋙ P ⟶
      DProf.totalMap (u := FG.1.toFunctor) (constTrans FG.1 FG.2) ⋙
        (prodOpIso Y.1 Y.2).hom.toFunctor ⋙ P' :=
  Functor.whiskerLeft (prodOpIso X.1 X.2).hom.toFunctor κ

/-- The components of `profDProfHom` of a composite, at a variable object: at the objects of the
hom-types of the unstraightening, the rules unfold the two sides into terms that are not
compared. -/
theorem tmor_profDProfHom_comp {Z : Cat.{v₁, u₁} × Cat.{v₂, u₂}} {FG : X ⟶ Y} {FG' : Y ⟶ Z}
    {P : Prof.{v₃, u₃, v₂, u₂, v₁, u₁}.Ob X} {P' : Prof.{v₃, u₃, v₂, u₂, v₁, u₁}.Ob Y}
    {P'' : Prof.{v₃, u₃, v₂, u₂, v₁, u₁}.Ob Z} (κ : P ⟶[FG] P') (κ' : P' ⟶[FG'] P'')
    {x : (∫ (constCat X.1 X.2 ⋙ opFunctor')).Total}
    {c c' : ((prodOpIso X.1 X.2).hom.toFunctor ⋙ P).obj x} (θ : c ⟶ c') :
    D2SFib.Straightening.Str.tmor (profDProfHom (κ ≫ᵈ κ')) θ =
      D2SFib.Straightening.Str.tmor (profDProfHom κ')
        (D2SFib.Straightening.Str.tmor (profDProfHom κ) θ) :=
  rfl

/-- **Street's two-sided Grothendieck construction**, fibred over `Cat × Cat`: a profunctor goes to
its unstraightening, and a morphism over `(F, G)` to the map of D2SFibs of its components. -/
def streetFunctor : Displayed.VertFunctor Prof.{v₃, u₃, v₂, u₂, v₁, u₁}
    TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} where
  obj {X} P := (⟨twoSidedUnstraightening P⟩ : TwoSidedFibCat X.1 X.2)
  map {X Y FG _ _} κ := (D2SFib.Straightening.unstraightenStrMap (A := X.1) (A' := Y.1)
    (u := FG.1) (τ := constTrans FG.1 FG.2) (profDProfHom κ)).toTwoSidedFibMap
  map_id _ := TwoSidedFibMap.ext (fun _ => rfl) fun _ => HEq.rfl
  map_comp κ κ' := TwoSidedFibMap.ext (fun _ => rfl) fun θ =>
    heq_of_eq (tmor_profDProfHom_comp κ κ' θ)

/-- **The straightening of split two-sided fibrations**, fibred over `Cat × Cat`: a two-sided
fibration goes to the profunctor of its fibres, and a map over `(F, G)` to the natural
transformation of its actions on the fibres. -/
def streetInverse : Displayed.VertFunctor TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}
    Prof.{v₃, u₃, v₂, u₂, v₁, u₁} where
  obj {X} E := (prodOpIso X.1 X.2).inv.toFunctor ⋙
    (D2SFib.Straightening.straightenObj (ofProd E.E) :
      (∫ (constCat X.1 X.2 ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃})
  map {X Y FG E E'} Φ := by
    kernel_exact Functor.whiskerLeft (prodOpIso X.1 X.2).inv.toFunctor
      (D2SFib.Straightening.straightenStrMap Φ.toD2SFibMap)
  map_id _ := NatTrans.ext (funext fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => rfl)

/-- The unit at `P`: the identity functors `P (a, b) ⥤ P (a, b)` of the unit of the straightening of
D2SFibs, whose fibres are those of `P`. -/
def streetUnitApp (P : Prof.{v₃, u₃, v₂, u₂, v₁, u₁}.Ob X) :
    ((Displayed.VertFunctor.id Prof.{v₃, u₃, v₂, u₂, v₁, u₁}).obj P :
        Prof.{v₃, u₃, v₂, u₂, v₁, u₁}.Fiber X) ≅
      (streetFunctor.{v₃, u₃, v₂, u₂, v₁, u₁} ⋙ᵥ streetInverse.{v₃, u₃, v₂, u₂, v₁, u₁}).obj P := by
  kernel_exact Functor.isoWhiskerLeft (prodOpIso X.1 X.2).inv.toFunctor
    (D2SFib.Straightening.unitApp ((prodOpIso X.1 X.2).hom.toFunctor ⋙ P))

/-- **The unit** `𝟭 ≅ streetFunctor ⋙ streetInverse`, by identity functors. -/
def streetUnitIso :
    Displayed.VertFunctor.id Prof.{v₃, u₃, v₂, u₂, v₁, u₁} ≅
      streetFunctor.{v₃, u₃, v₂, u₂, v₁, u₁} ⋙ᵥ streetInverse.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  Displayed.VertNatIso.ofComponents (fun P => streetUnitApp P) fun _ => by kernel_rfl'

/-- `∫ (constCat A B)`, as a split opfibration over `A`. -/
abbrev constOb (X : Cat.{v₁, u₁} × Cat.{v₂, u₂}) : SplitOpfibOb.{v₂, u₂} X.1 :=
  { toDisplayed := ∫ (constCat X.1 X.2), splitOpfib := unstraightenSplitOpfib _ }

/-- The counit at `E`: that of the straightening of D2SFibs over `constCat A B`
(`D2SFib.Straightening.counitFiberApp`), through the identification of two-sided fibrations with
D2SFibs (`twoSidedEquiv`). -/
def streetCounitApp (E : TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}.Ob X) :
    ((streetInverse.{v₃, u₃, v₂, u₂, v₁, u₁} ⋙ᵥ streetFunctor.{v₃, u₃, v₂, u₂, v₁, u₁}).obj E :
        TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}.Fiber X) ≅
      (Displayed.VertFunctor.id TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}).obj E := by
  kernel_exact (ofD2SFib X.1 X.2).mapIso (D2SFib.Straightening.counitFiberApp (constCat X.1 X.2)
    ((toD2SFib X.1 X.2).obj E)) ≪≫ ((twoSidedEquiv X.1 X.2).unitIso.app E).symm

/-- **The counit** `streetInverse ⋙ streetFunctor ≅ 𝟭`. It is natural in the maps of two-sided
fibrations over any `(F, G)`, by the naturality of the counit of the straightening of D2SFibs
(`D2SFib.Straightening.Counit.map_naturality`). -/
def streetCounitIso :
    streetInverse.{v₃, u₃, v₂, u₂, v₁, u₁} ⋙ᵥ streetFunctor.{v₃, u₃, v₂, u₂, v₁, u₁} ≅
      Displayed.VertFunctor.id TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  Displayed.VertNatIso.ofComponents (fun E => streetCounitApp E) fun {X Y FG E E'} Φ => by
    refine TwoSidedFibMap.ext (fun _ => rfl) ?_
    kernel_exact fun {x y : X.1 × X.2} {h : x ⟶ y} {e e'} θ =>
      heq_of_eq (D2SFib.Straightening.Counit.map_naturality (B := constOb X) (B' := constOb Y)
        (H := StrictTrans.unstraighten (u := FG.1.toFunctor) (constTrans FG.1 FG.2))
        (E := (toD2SFib X.1 X.2).obj E) (E' := (toD2SFib Y.1 Y.2).obj E') Φ.toD2SFibMap
        (a := x.1) (a' := y.1) (α := h.1) (b := x.2) (b' := y.2) (g := h.2) (c := e) (c' := e')
        θ).symm

/-- **Street's equivalence between profunctors and split two-sided fibrations, fibred over
`Cat × Cat`**: the two-sided Grothendieck construction is an equivalence over `Cat × Cat`, with
inverse the straightening. -/
def streetEquivFibred :
    Displayed.VertEquivalence Prof.{v₃, u₃, v₂, u₂, v₁, u₁}
      TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} where
  functor := streetFunctor
  inverse := streetInverse
  unitIso := streetUnitIso
  counitIso := streetCounitIso

end Street

/-! ## The square of the remark -/

section Square

attribute [local instance] splitD2SFibOfTwoSided splitTwoSidedToProd

/-- **The inclusion of `Cat × Cat` into `ICat`**, the total category of `ICatStr`: `(A, B)` goes to
`constCat A B`, and `(F, G)` to `constTrans F G`. -/
def constFunctor : Cat.{v₁, u₁} × Cat.{v₂, u₂} ⥤ ICatStr.{v₂, u₂, v₁, u₁}.Total where
  obj X := ⟨X.1, constCat X.1 X.2⟩
  map FG := ⟨FG.1, constTrans FG.1 FG.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A doubly displayed functor over `H`, as a displayed functor over the total functor of `H`
between the categories displayed over the total categories. -/
def DDFunctor.overTotal {A A' : Type*} [Category A] [Category A'] {u : A ⥤ A'} {B : Displayed A}
    {B' : Displayed A'} {H : DispFunctor u B B'} {C : DoubleDisplayed B}
    {C' : DoubleDisplayed B'} (Φ : DDFunctor H C C') : DispFunctor H.total C.overTotal C'.overTotal
    where
  obj c := Φ.obj c
  map θ := Φ.map θ

/-- **The inclusion of profunctors into dependent profunctors**, over `constFunctor`: `P` goes to
`prodOpIso.hom ⋙ P`, and a morphism over `(F, G)` to its whiskering. -/
def profIncl : DispFunctor constFunctor.{v₂, u₂, v₁, u₁} Prof.{v₃, u₃, v₂, u₂, v₁, u₁}
    DProf.{v₃, u₃, v₂, u₂, v₁, u₁}.overTotal where
  obj {X} P := (prodOpIso X.1 X.2).hom.toFunctor ⋙ P
  map κ := profDProfHom κ
  map_id _ := NatTrans.ext (funext fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => rfl)

/-- **The inclusion of two-sided fibrations into D2SFibs**, over `constFunctor`: `E` goes to
`ofProd E`, and a map over `(F, G)` to the same functor, a map of D2SFibs over the unstraightening
of `constTrans F G`. -/
def twoSidedIncl :
    DispFunctor constFunctor.{v₂, u₂, v₁, u₁} TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}
      D2SFib.Straightening.D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁}.overTotal where
  obj E := (⟨ofProd E.E⟩ : D2SFibCat _)
  map Φ := Φ.toD2SFibMap
  map_id _ := D2SFibMap.ext (DDFunctor.ext (fun _ => rfl) fun _ => HEq.rfl)
  map_comp _ _ := D2SFibMap.ext (DDFunctor.ext (fun _ => rfl) fun _ => HEq.rfl)

/-- Maps of D2SFibs over the same opcartesian functor, between equal D2SFibs, are heterogeneously
equal when their doubly displayed functors are. -/
theorem d2sFibMap_hext {A A' : Type*} [Category A] [Category A'] {u : A ⥤ A'} {B : Displayed A}
    {B' : Displayed A'} [SplitOpfib B] [SplitOpfib B'] {H : OpcartesianFunctor u B B'}
    {E₁ E₂ : D2SFibCat.{v₃, u₃} B} {E₁' E₂' : D2SFibCat.{v₃, u₃} B'} (hE : E₁ = E₂)
    (hE' : E₁' = E₂') {Φ : D2SFibMap H E₁.C E₁'.C} {Ψ : D2SFibMap H E₂.C E₂'.C}
    (h : Φ.toDDFunctor ≍ Ψ.toDDFunctor) : Φ ≍ Ψ := by
  subst hE hE'
  exact heq_of_eq (D2SFibMap.ext (eq_of_heq h))

/-- The D2SFib of the two-sided fibration of the unstraightening of `P` is that unstraightening:
the same category and chosen lifts, whose cartesian structures are unique. -/
theorem twoSidedIncl_obj_streetFunctor_obj {X : Cat.{v₁, u₁} × Cat.{v₂, u₂}}
    (P : Prof.{v₃, u₃, v₂, u₂, v₁, u₁}.Ob X) :
    twoSidedIncl.{v₃, u₃, v₂, u₂, v₁, u₁}.obj (streetFunctor.{v₃, u₃, v₂, u₂, v₁, u₁}.obj P) =
      (D2SFib.Straightening.unstraightenICat.{v₃, u₃, v₂, u₂, v₁, u₁}.overTotal).obj
        (profIncl.{v₃, u₃, v₂, u₂, v₁, u₁}.obj P) :=
  D2SFibCat.ext rfl (heq_of_eq (SplitD2SFib.ext (D2SFib.ext rfl HEq.rfl rfl HEq.rfl)))

/-- **The square of the remark commutes**: Street's construction followed by the inclusion of
two-sided fibrations into D2SFibs is the inclusion of profunctors into dependent profunctors
followed by the unstraightening of dependent profunctors, as displayed functors over
`constFunctor : Cat × Cat ⥤ ICat`. -/
theorem streetFunctor_comp_twoSidedIncl :
    DispFunctor.comp streetFunctor.{v₃, u₃, v₂, u₂, v₁, u₁} twoSidedIncl.{v₃, u₃, v₂, u₂, v₁, u₁} =
      DispFunctor.comp profIncl.{v₃, u₃, v₂, u₂, v₁, u₁}
        D2SFib.Straightening.unstraightenICat.{v₃, u₃, v₂, u₂, v₁, u₁}.overTotal :=
  DispFunctor.ext (fun P => twoSidedIncl_obj_streetFunctor_obj P) fun {_ _ _ P P'} _ =>
    d2sFibMap_hext (twoSidedIncl_obj_streetFunctor_obj P) (twoSidedIncl_obj_streetFunctor_obj P')
      HEq.rfl

end Square

end DoubleDisplayed
