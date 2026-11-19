import DoubleDisplayed.D2SFib.RAlgebra
import Displayed.Fibration.RAlgebraEquiv
import DoubleDisplayed.D2SFib.Category

/-!
# Fibrations in the 2-category of split opfibrations are D2SFibs

The converse of `D2SFib/RAlgebra`, which completes the paper's remark that D2SFibs are the
fibrations in the 2-category `SplitOpfibStr₂ A` of split opfibrations over `A`. Let `C` be doubly
displayed over a split opfibration `B` over `A`, with a split opfibration half (`D2SPush`), so that
its total is a split opfibration over `A` and the projection `q : C.total ⟶ B` is a 1-cell of
`SplitOpfibStr₂ A`. Then **the split D2SFib structures on `C` with these pushforwards are the
`R'`-algebra structures on `q`** (`splitD2SFibEquivRAlg`), for the dual comma AWFS
(`TwoCategory/Factorization/DualComma`).

## From an algebra to a D2SFib

An `R'`-algebra structure on `q` (`RAlgStr₂`) is reduced to the fibres of `B`, where it is an
algebra in `Cat`, that is a split fibration (`Displayed.Fibration.splitFibEquiv`):

* over `a`, `C` is a category `fiberDisp C a` displayed over the fibre `B_a`, whose total category
  is the fibre of `C.total` (`totalTo`, `totalFrom`);
* the fibres of the comma objects `B/q` and `B/R'q` of `SplitOpfibStr₂ A` are the comma categories
  of the projection of `fiberDisp C a` and of its comma category (`commaTo`, `comma₂To`), and the
  restrictions over `a` of the 1-cells `L'q`, `μ_q` and `R' m` of the dual comma factorization are
  those of `Cat`, by `rfl` in the kernel (`lMap_commaTo`, `compMap_commaTo`,
  `commaMap_sqFib_commaTo`);
* so the action restricts to an algebra in `Cat` over each `a` (`RAlgStr₂.fiberRAlg`), whose
  split fibration gives the chosen pullbacks and cartesian lifts over `a` (`RAlgStr₂.pull`,
  `RAlgStr₂.pullLift`): the action at `(b, ⟨b', x⟩, β)` and at `(β, 𝟙)`, transported.

The action preserves the chosen lifts of `B/q`, which give the interchange: on objects, since
`push α (b, ⟨b', x⟩, β) = (push α b, ⟨push α b', push α x⟩, pushMap α β)` (`RAlgStr₂.push_pull`),
and on lifts, since the action sends the square `(β, 𝟙) ≫ olift α = olift α ≫ (pushMap α β, 𝟙)` of
`B/q` to the square of the interchange (`RAlgStr₂.pushLift_pullLift`). Some of these types are only
equal through the rule `push_pull` of the D2SFib being built, which the checker applies in one
direction: the statements are phrased so that it never needs the other.

## The equivalence

The algebra of the D2SFib of an algebra is that algebra (`RAlgStr₂.toRAlgStr₂_splitD2SFib`): the
two actions agree on objects and on vertical morphisms, by the uniqueness of factorizations
through the chosen cartesian lifts, and opcartesian functors are determined by these
(`opcartesianFunctor_ext_vert`). Conversely, a D2SFib is the D2SFib of its algebra
(`splitD2SFib_toRAlgStr₂`), whose pullbacks and cartesian lifts are its own
(`pull_eq_act`, `pullLift_eq_act`).
-/

universe v₁ u₁ u

open CategoryTheory TwoCategory

namespace DoubleDisplayed.D2SFib

open Displayed

open scoped Displayed DoubleDisplayed

variable {A : Type u₁} [Category.{v₁} A]

/-! ## Fibres -/

section Fiber

/-- The restriction of a 1-cell of `SplitOpfibStr₂ A` to the fibres over `a`. -/
def fib {X Y : SplitOpfibStr₂.{u} A} (H : X ⟶ Y) (a : A) :
    Cat.of (X.D.Fiber a) ⟶ Cat.of (Y.D.Fiber a) :=
  Functor.toCatHom
    { obj x := H.toPre.obj x
      map φ := H.toPre.map φ
      map_id _ := rfl
      map_comp _ _ := rfl }

/-- The restriction of a composite is the composite of the restrictions. -/
theorem fib_comp {X Y Z : SplitOpfibStr₂.{u} A} (H : X ⟶ Y) (K : Y ⟶ Z) (a : A) :
    fib (H ≫ K) a = fib H a ≫ fib K a :=
  rfl

/-- The restriction of an identity is the identity. -/
theorem fib_id (X : SplitOpfibStr₂.{u} A) (a : A) : fib (𝟙 X) a = 𝟙 _ :=
  rfl

variable {B : SplitOpfibStr₂.{u} A} (C : DoubleDisplayed.{u, u} B.D)

/-- **The restriction of `C` over the fibre of `B` over `a`**, a category displayed over it: its
objects over `b` and morphisms over a vertical `β` are those of `C`. -/
def fiberDisp (a : A) : Displayed.{u, u} (Cat.of (B.D.Fiber a)) where
  Ob b := C.Ob b
  Hom β x y := C.Hom β x y
  id x := C.id x
  comp θ θ' := θ ≫ᵈᵈ θ'

variable [SplitD2SPush C]

/-- The fibre of the total of `C` over `a` is the total category of `fiberDisp C a`: the same
objects, and morphisms with the same components. -/
def totalTo (a : A) : (totalObj C).D.Fiber a ⥤ (fiberDisp C a).Total where
  obj x := x
  map F := ⟨F.base, F.fiber⟩

/-- The inverse of `totalTo`. -/
def totalFrom (a : A) : (fiberDisp C a).Total ⥤ (totalObj C).D.Fiber a where
  obj x := x
  map F := ⟨F.base, F.fiber⟩

/-- The comma category of the projection of `fiberDisp C a` is the fibre of the comma object
`B/q`: the same objects, and morphisms with the same components. -/
def commaTo (a : A) :
    ↑(DualComma.commaObj (fiberDisp C a).πArr) ⥤ (DualComma.commaObj (qArr C)).D.Fiber a where
  obj c := ⟨c.left, (totalFrom C a).obj c.right, c.hom⟩
  map φ := ⟨φ.left, (totalFrom C a).map φ.right, φ.w⟩

/-- The comma category of the projection of the comma category of `fiberDisp C a` is the fibre of
the comma object `B/R'q`. -/
def comma₂To (a : A) :
    ↑(DualComma.commaObj (DualComma.rMonad.T.obj (fiberDisp C a).πArr)) ⥤
      (DualComma.commaObj (DualComma.rMonad.T.obj (qArr C))).D.Fiber a where
  obj X := ⟨X.left, (commaTo C a).obj X.right, X.hom⟩
  map Ψ := ⟨Ψ.left, (commaTo C a).map Ψ.right, Ψ.w⟩

/-! The restrictions of the 1-cells of the dual comma factorization of `q` over `a` are those of
the projection of `fiberDisp C a`, through `commaTo` and `comma₂To`. -/

theorem lMap_commaTo (a : A) :
    DualComma.lMap (fiberDisp C a).πArr ≫ (commaTo C a).toCatHom =
      (totalFrom C a).toCatHom ≫ fib (DualComma.lMap (qArr C)) a := by
  kernel_rfl'

theorem compMap_commaTo (a : A) :
    DualComma.compMap (fiberDisp C a).πArr ≫ (commaTo C a).toCatHom =
      (comma₂To C a).toCatHom ≫ fib (DualComma.compMap (qArr C)) a := by
  kernel_rfl'

theorem cone_left_commaTo (a : A) :
    (commaTo C a).toCatHom ≫ fib (DualComma.cone (qArr C)).left a =
      (DualComma.cone (fiberDisp C a).πArr).left := by
  kernel_rfl'

theorem totalTo_π (a : A) :
    (totalTo C a).toCatHom ≫ (fiberDisp C a).π.toCatHom = fib (proj C) a := by
  kernel_rfl'

end Fiber

/-! ## Algebra structures on the projection -/

section RAlgStr

variable {B : SplitOpfibStr₂.{u} A} (C : DoubleDisplayed.{u, u} B.D) [SplitD2SPush C]

/-- **The `R'`-algebra structures on the projection `q : C.total ⟶ B`** in `SplitOpfibStr₂ A`,
for the dual comma AWFS: the actions `R' q ⟶ q` satisfying the unit and associativity laws. -/
structure RAlgStr₂ where
  /-- The action. -/
  act : DualComma.rMonad.T.obj (qArr C) ⟶ qArr C
  unit : DualComma.rMonad.η (qArr C) ≫ act = 𝟙 (qArr C)
  assoc : DualComma.rMonad.μ (qArr C) ≫ act = DualComma.rMonad.T.map act ≫ act

variable {C}

/-- A square `R' q ⟶ q` restricted over `a`, a square `R' π ⟶ π` of `Arr Cat` for the projection
`π` of `fiberDisp C a`. -/
def sqFib (m : DualComma.rMonad.T.obj (qArr C) ⟶ qArr C) (a : A) :
    DualComma.rMonad.T.obj (fiberDisp C a).πArr ⟶ (fiberDisp C a).πArr where
  left := (commaTo C a).toCatHom ≫ fib m.left a ≫ (totalTo C a).toCatHom
  right := fib m.right a
  w := by
    kernel_exact (congrArg ((commaTo C a).toCatHom ≫ fib m.left a ≫ ·) (totalTo_π C a)).trans
      ((congrArg ((commaTo C a).toCatHom ≫ ·) (fib_comp m.left (proj C) a).symm).trans
        ((congrArg (fun H => (commaTo C a).toCatHom ≫ fib H a) m.w).trans
          ((congrArg ((commaTo C a).toCatHom ≫ ·) (fib_comp _ m.right a)).trans
            (congrArg (· ≫ fib m.right a) (cone_left_commaTo C a)))))

/-- `R'` applied to the restriction of a square is the restriction of `R'` applied to it. -/
theorem commaMap_sqFib_commaTo (m : DualComma.rMonad.T.obj (qArr C) ⟶ qArr C) (a : A) :
    DualComma.commaMap (sqFib m a) ≫ (commaTo C a).toCatHom =
      (comma₂To C a).toCatHom ≫ fib (DualComma.commaMap m) a := by
  kernel_rfl'

namespace RAlgStr₂

variable (r : RAlgStr₂ C) (a : A)

/-- **The algebra restricted over `a`**: an `R'`-algebra structure on the projection of
`fiberDisp C a`, in `Cat`. -/
def fiberRAlg : Fibration.RAlgStr (Cat.of (B.D.Fiber a)) (fiberDisp C a) where
  act := sqFib r.act a
  unit := Arr.Hom.ext
    (by kernel_exact (congrArg (· ≫ fib r.act.left a ≫ (totalTo C a).toCatHom)
      (lMap_commaTo C a)).trans (congrArg (fun H => (totalFrom C a).toCatHom ≫ fib H a ≫
        (totalTo C a).toCatHom) (congrArg Arr.Hom.left r.unit)))
    (by kernel_exact congrArg (fun H => fib H a) (congrArg Arr.Hom.right r.unit))
  assoc := Arr.Hom.ext
    (by kernel_exact (congrArg (· ≫ fib r.act.left a ≫ (totalTo C a).toCatHom)
      (compMap_commaTo C a)).trans ((congrArg (fun H => (comma₂To C a).toCatHom ≫ fib H a ≫
        (totalTo C a).toCatHom) (congrArg Arr.Hom.left r.assoc)).trans
          (congrArg (· ≫ fib r.act.left a ≫ (totalTo C a).toCatHom)
            (commaMap_sqFib_commaTo r.act a).symm)))
    (by kernel_exact congrArg (fun H => fib H a) (congrArg Arr.Hom.right r.assoc))

/-- The split fibration over `a` of the algebra, by `Fibration.splitFibEquiv`. -/
@[instance_reducible]
def fiberSplitFib : SplitFib (fiberDisp C a) :=
  (Fibration.splitFibEquiv (fiberDisp C a)).symm (r.fiberRAlg a)

end RAlgStr₂

end RAlgStr

/-! ## The D2SFib of an algebra -/

section Congr

variable {B : SplitOpfibStr₂.{u} A} {C : DoubleDisplayed.{u, u} B.D}

/-- Functors preserve heterogeneous equality of morphisms between equal objects. -/
theorem map_hcongr {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {x x' y y' : 𝒞}
    (hx : x = x') (hy : y = y') {f : x ⟶ y} {f' : x' ⟶ y'} (h : f ≍ f') : F.map f ≍ F.map f' := by
  subst hx hy
  cases h
  rfl

/-- The fibres of heterogeneously equal morphisms of the total of `C` are heterogeneously
equal. -/
theorem fiber_hcongr {a a' : A} {α : a ⟶ a'} {X X' : C.total.Ob a} {Y Y' : C.total.Ob a'}
    (hX : X = X') (hY : Y = Y') {F : X ⟶[α] Y} {G : X' ⟶[α] Y'} (h : F ≍ G) :
    F.fiber ≍ G.fiber := by
  subst hX hY
  cases h
  rfl

/-- Composites of heterogeneously equal morphisms of the total of `C` between equal objects are
heterogeneously equal. -/
theorem total_comp_hcongr {a a' a'' : A} {f : a ⟶ a'} {g : a' ⟶ a''} {X X' : C.total.Ob a}
    {Y Y' : C.total.Ob a'} {Z Z' : C.total.Ob a''} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {F : X ⟶[f] Y} {F' : X' ⟶[f] Y'} (hF : F ≍ F') {G : Y ⟶[g] Z} {G' : Y' ⟶[g] Z'}
    (hG : G ≍ G') : F ≫ᵈ G ≍ F' ≫ᵈ G' := by
  subst hX hY hZ
  cases hF
  cases hG
  rfl

/-- Composites of heterogeneously equal morphisms of `C`, over heterogeneously equal morphisms
between equal objects of `B`, are heterogeneously equal. -/
theorem comp_hcongr {a a' a'' : A} {f : a ⟶ a'} {f' : a' ⟶ a''} {b₁ b₁' : B.D.Ob a}
    {b₂ b₂' : B.D.Ob a'} {b₃ b₃' : B.D.Ob a''} (hb₁ : b₁ = b₁') (hb₂ : b₂ = b₂') (hb₃ : b₃ = b₃')
    {g : b₁ ⟶[f] b₂} {g' : b₁' ⟶[f] b₂'} (hg : g ≍ g') {k : b₂ ⟶[f'] b₃} {k' : b₂' ⟶[f'] b₃'}
    (hk : k ≍ k') {c₁ : C.Ob b₁} {c₁' : C.Ob b₁'} (hc₁ : c₁ ≍ c₁') {c₂ : C.Ob b₂} {c₂' : C.Ob b₂'}
    (hc₂ : c₂ ≍ c₂') {c₃ : C.Ob b₃} {c₃' : C.Ob b₃'} (hc₃ : c₃ ≍ c₃') {θ : c₁ ⟶[[g]] c₂}
    {θ' : c₁' ⟶[[g']] c₂'} (hθ : θ ≍ θ') {ψ : c₂ ⟶[[k]] c₃} {ψ' : c₂' ⟶[[k']] c₃'}
    (hψ : ψ ≍ ψ') : θ ≫ᵈᵈ ψ ≍ θ' ≫ᵈᵈ ψ' := by
  subst hb₁ hb₂ hb₃
  cases hg
  cases hk
  cases hc₁
  cases hc₂
  cases hc₃
  cases hθ
  cases hψ
  rfl

variable [SplitD2SPush C]

/-- The chosen pushforwards of heterogeneously equal objects are heterogeneously equal. -/
theorem push_hcongr {a a' : A} (α : a ⟶ a') {b b' : B.D.Ob a} (hb : b = b') {y : C.Ob b}
    {y' : C.Ob b'} (hy : y ≍ y') : D2SPush.push α y ≍ D2SPush.push α y' := by
  subst hb
  cases hy
  rfl

/-- The chosen opcartesian lifts of heterogeneously equal objects are heterogeneously equal. -/
theorem pushLift_hcongr {a a' : A} (α : a ⟶ a') {b b' : B.D.Ob a} (hb : b = b') {y : C.Ob b}
    {y' : C.Ob b'} (hy : y ≍ y') : D2SPush.pushLift α y ≍ D2SPush.pushLift α y' := by
  subst hb
  cases hy
  rfl

end Congr

section OfRAlg

variable {B : SplitOpfibStr₂.{u} A} {C : DoubleDisplayed.{u, u} B.D} [SplitD2SPush C]

/-- The objects `(b, ⟨b', x⟩, β)` of the comma object `B/q` over `a`. -/
abbrev QOb (C : DoubleDisplayed.{u, u} B.D) [SplitD2SPush C] (a : A) :=
  (DualComma.commaObj (qArr C)).D.Ob a

namespace RAlgStr₂

variable (r : RAlgStr₂ C)

/-- The chosen pullback of `x` along `β`, that of the split fibration over `a`: the action at
`(b, ⟨b', x⟩, β)`, transported along the equation of its first component. -/
def pull {a : A} {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b') : C.Ob b :=
  (r.fiberRAlg a).toActData.pull (D := fiberDisp C a) β x

/-- The chosen cartesian lift of `β` at `x`, that of the split fibration over `a`: the action at
`(β, 𝟙) : (b, ⟨b', x⟩, β) ⟶ (b', ⟨b', x⟩, 𝟙)`, transported. -/
def pullLift {a : A} {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b') : r.pull β x ⟶[[β]] x :=
  (r.fiberRAlg a).toActData.clift (D := fiberDisp C a) β x

/-- The chosen cartesian lifts are cartesian among the morphisms over the fibre. -/
def isCartesianPullLift {a : A} {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b') :
    DoubleDisplayed.IsCartesian (r.pullLift β x) :=
  let H := (r.fiberRAlg a).toActData.fib.isCartesianClift (D := fiberDisp C a) β x
  { lift := fun {_} g₀ {_} χ => H.lift g₀ χ
    lift_fac := fun {_} g₀ {_} χ => H.lift_fac g₀ χ
    lift_uniq := fun {_ _ _ _} ξ h => H.lift_uniq ξ h }

/-- The action at `(b, ⟨b', x⟩, β)` is `⟨b, pull β x⟩`. -/
theorem act_obj {a : A} {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b') :
    r.act.left.toPre.obj (⟨b, ⟨b', x⟩, β⟩ : QOb C a) = ⟨b, r.pull β x⟩ :=
  (r.fiberRAlg a).toActData.tot_pull (D := fiberDisp C a) β x

/-- **The interchange of the chosen pullbacks and pushforwards**: the action preserves the
pushforwards of `B/q`, which push `(b, ⟨b', x⟩, β)` to `(push α b, ⟨push α b', push α x⟩,
pushMap α β)`. -/
theorem push_pull {a a' : A} (α : a ⟶ a') {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b') :
    D2SPush.push α (r.pull β x) = r.pull (B.D.pushMap α β) (D2SPush.push α x) := by
  have h₁ := congrArg (Opfib.push α) (r.act_obj β x)
  have h₂ := r.act_obj (B.D.pushMap α β) (D2SPush.push α x)
  have h₃ : r.act.left.toPre.obj (Opfib.push α (⟨b, ⟨b', x⟩, β⟩ : QOb C a)) =
      Opfib.push α (r.act.left.toPre.obj ⟨b, ⟨b', x⟩, β⟩) :=
    r.act.left.toPre.obj_push α _
  have h : (⟨B.D.push α b, D2SPush.push α (r.pull β x)⟩ : C.total.Ob a') =
      ⟨B.D.push α b, r.pull (B.D.pushMap α β) (D2SPush.push α x)⟩ := by
    kernel_exact h₁.symm.trans (h₃.symm.trans h₂)
  exact eq_of_heq (Sigma.mk.inj h).2

/-- The cloven D2SFib of the algebra: the chosen pullbacks of its fibres, and the chosen
pushforwards of `C`. -/
@[instance_reducible]
def d2sFib : D2SFib C where
  pull β x := r.pull β x
  pullLift β x := r.pullLift β x
  isCartesianPullLift β x := r.isCartesianPullLift β x
  push α _ x := D2SPush.push α x
  pushLift α _ x := D2SPush.pushLift α x
  isOpcartesianPushLift α _ x := D2SPush.isOpcartesianPushLift α x

/-- The pre-split D2SFib of the algebra: its fibres are split, and the pushforwards interchange
with the pullbacks (`push_pull`). -/
@[instance_reducible]
def preSplitD2SFib : PreSplitD2SFib C :=
  @PreSplitD2SFib.mk _ _ _ _ C r.d2sFib
    (fun x => (r.fiberRAlg _).toActData.pull_id (D := fiberDisp C _) x)
    (fun β γ x => (r.fiberRAlg _).toActData.pull_comp (D := fiberDisp C _) β γ x)
    (fun x => PreSplitD2SPush.push_id x)
    (fun α α' _ x => PreSplitD2SPush.push_comp α α' x)
    (fun α _ _ β x => r.push_pull α β x)

/-- The chosen cartesian lift of an identity is the identity. -/
theorem pullLift_id_heq {a : A} {b : B.D.Ob a} (x : C.Ob b) :
    @D2SFib.pullLift _ _ _ _ C r.d2sFib _ _ _ (B.D.id b) x ≍ C.id x :=
  (r.fiberRAlg a).toActData.clift_id_heq (D := fiberDisp C a) x

/-- The chosen cartesian lift of a composite is the composite of the chosen cartesian lifts. -/
theorem pullLift_comp_heq {a : A} {b b' b'' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (γ : b' ⟶[𝟙 a] b'')
    (x : C.Ob b'') :
    @D2SFib.pullLift _ _ _ _ C r.d2sFib _ _ _ (β ≫ᵈ γ) x ≍
      @D2SFib.pullLift _ _ _ _ C r.d2sFib _ _ _ β (@D2SFib.pull _ _ _ _ C r.d2sFib _ _ _ γ x) ≫ᵈᵈ
        @D2SFib.pullLift _ _ _ _ C r.d2sFib _ _ _ γ x :=
  (r.fiberRAlg a).toActData.clift_comp_heq (D := fiberDisp C a) β γ x

/-- The morphism `(β, 𝟙) : (b, ⟨b', x⟩, β) ⟶ (b', ⟨b', x⟩, 𝟙)` of `B/q`, over `𝟙 a`. -/
def qCounit {a : A} {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b') :
    (DualComma.commaObj (qArr C)).D.Hom (𝟙 a) (⟨b, ⟨b', x⟩, β⟩ : QOb C a)
      (⟨b', ⟨b', x⟩, 𝟙ᵈ b'⟩ : QOb C a) :=
  ⟨β, 𝟙ᵈ _, rfl⟩

/-- The action is a retraction of `L' q : y ↦ (y.1, y, 𝟙)`, on objects. -/
theorem act_obj_unit {a : A} (y : C.total.Ob a) :
    r.act.left.toPre.obj (⟨y.1, y, 𝟙ᵈ y.1⟩ : QOb C a) = y :=
  (r.fiberRAlg a).toActData.unit_obj (D := fiberDisp C a) y

/-- **The chosen cartesian lift of `β` at `x` is the action at `(β, 𝟙)`**, as morphisms of the
total of `C`. -/
theorem pullLift_heq_act {a : A} {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b') :
    (⟨β, r.pullLift β x⟩ : (C.total).Hom (𝟙 a) ⟨b, r.pull β x⟩ ⟨b', x⟩) ≍
      r.act.left.toPre.map (qCounit β x) := by
  have h := map_hcongr (totalFrom C a)
    ((r.fiberRAlg a).toActData.tot_pull (D := fiberDisp C a) β x).symm
    ((r.fiberRAlg a).toActData.unit_obj (D := fiberDisp C a) ⟨b', x⟩).symm
    ((r.fiberRAlg a).toActData.totalMk_clift (D := fiberDisp C a) β x)
  kernel_exact h

/-- The square `(β, 𝟙) ≫ olift α = olift α ≫ (pushMap α β, 𝟙)` of `B/q` over `α`, by the
interchange rule of `B`. -/
theorem qCounit_olift {a a' : A} (α : a ⟶ a') {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b')
    (x : C.Ob b') :
    @Eq ((DualComma.commaObj (qArr C)).D.Hom α (⟨b, ⟨b', x⟩, β⟩ : QOb C a)
        (Opfib.push (D := (DualComma.commaObj (qArr C)).D) α (⟨b', ⟨b', x⟩, 𝟙ᵈ b'⟩ : QOb C a)))
      ((DualComma.commaObj (qArr C)).D.comp (f := 𝟙 a) (g := α) (qCounit β x)
        (Opfib.olift (D := (DualComma.commaObj (qArr C)).D) α
          (⟨b', ⟨b', x⟩, 𝟙ᵈ b'⟩ : QOb C a)))
      ((DualComma.commaObj (qArr C)).D.comp (f := α) (g := 𝟙 a')
        (Opfib.olift (D := (DualComma.commaObj (qArr C)).D) α (⟨b, ⟨b', x⟩, β⟩ : QOb C a))
        (qCounit (B.D.pushMap α β) (D2SPush.push α x))) :=
  rfl

/-- The D2SFib of the pre-split D2SFib of the algebra, through which its rules apply. -/
abbrev d2sFib' : D2SFib C :=
  @PreSplitD2SFib.toD2SFib _ _ _ _ C r.preSplitD2SFib

/-- **The interchange of the chosen lifts**: the action preserves the chosen lifts, and sends the
square `qCounit_olift` of `B/q` to the square of the interchange, between the chosen lifts. -/
theorem pushLift_pullLift {a a' : A} (α : a ⟶ a') {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b')
    (x : C.Ob b') :
    @D2SFib.pullLift _ _ _ _ C r.d2sFib' _ _ _ β x ≫ᵈᵈ
        @D2SFib.pushLift _ _ _ _ C r.d2sFib' _ _ α _ x =
      @D2SFib.pushLift _ _ _ _ C r.d2sFib' _ _ α _
          (@D2SFib.pull _ _ _ _ C r.d2sFib' _ _ _ β x) ≫ᵈᵈ
        @D2SFib.pullLift _ _ _ _ C r.d2sFib' _ _ _ (B.D.pushMap α β)
          (@D2SFib.push _ _ _ _ C r.d2sFib' _ _ α _ x) := by
  let L := r.act.left.toPre
  let c : QOb C a := ⟨b, ⟨b', x⟩, β⟩
  let e : QOb C a := ⟨b', ⟨b', x⟩, 𝟙ᵈ b'⟩
  have hc : L.obj c = ⟨b, r.pull β x⟩ := r.act_obj β x
  have he : L.obj e = ⟨b', x⟩ := r.act_obj_unit ⟨b', x⟩
  have hc' := r.act_obj (B.D.pushMap α β) (D2SPush.push α x)
  have he' := r.act_obj_unit ⟨B.D.push α b', D2SPush.push α x⟩
  -- The two composites, in the total of `C`.
  let T₁ : C.total.Hom α (⟨b, r.pull β x⟩ : C.total.Ob a)
      (⟨B.D.push α b', D2SPush.push α x⟩ : C.total.Ob a') :=
    C.total.comp (f := 𝟙 a) (g := α)
      (⟨β, r.pullLift β x⟩ : C.total.Hom (𝟙 a) (⟨b, r.pull β x⟩ : C.total.Ob a) ⟨b', x⟩)
      (Opfib.olift (D := C.total) α (⟨b', x⟩ : C.total.Ob a))
  let T₂ : C.total.Hom α (⟨b, @D2SFib.pull _ _ _ _ C r.d2sFib' _ _ _ β x⟩ : C.total.Ob a)
      (⟨B.D.push α b', @D2SFib.push _ _ _ _ C r.d2sFib' _ _ α _ x⟩ : C.total.Ob a') :=
    C.total.comp (f := α) (g := 𝟙 a')
    (⟨B.D.olift α b, @D2SFib.pushLift _ _ _ _ C r.d2sFib' _ _ α _
        (@D2SFib.pull _ _ _ _ C r.d2sFib' _ _ _ β x)⟩ :
      C.total.Hom α (⟨b, @D2SFib.pull _ _ _ _ C r.d2sFib' _ _ _ β x⟩ : C.total.Ob a)
        ⟨B.D.push α b, @D2SFib.push _ _ _ _ C r.d2sFib' _ _ α _
          (@D2SFib.pull _ _ _ _ C r.d2sFib' _ _ _ β x)⟩)
    (⟨B.D.pushMap α β, @D2SFib.pullLift _ _ _ _ C r.d2sFib' _ _ _ (B.D.pushMap α β)
        (@D2SFib.push _ _ _ _ C r.d2sFib' _ _ α _ x)⟩ :
      C.total.Hom (𝟙 a') (⟨B.D.push α b, @D2SFib.push _ _ _ _ C r.d2sFib' _ _ α _
          (@D2SFib.pull _ _ _ _ C r.d2sFib' _ _ _ β x)⟩ : C.total.Ob a')
        ⟨B.D.push α b', @D2SFib.push _ _ _ _ C r.d2sFib' _ _ α _ x⟩)
  -- The square of `B/q`, sent by the action to a square of the total of `C`.
  have hM := congrArg L.map (qCounit_olift α β x)
  -- The chosen opcartesian lifts of the D2SFib are those of `C`.
  have gen : ∀ {b₀ : B.D.Ob a} (y : C.Ob b₀),
      (⟨B.D.olift α b₀, @D2SFib.pushLift _ _ _ _ C r.d2sFib' _ _ α _ y⟩ :
        C.total.Hom α (⟨b₀, y⟩ : C.total.Ob a)
          ⟨B.D.push α b₀, @D2SFib.push _ _ _ _ C r.d2sFib' _ _ α _ y⟩) ≍
        Opfib.olift (D := C.total) α (⟨b₀, y⟩ : C.total.Ob a) :=
    fun _ => HEq.rfl
  have h₁ : T₁ ≍ L.map ((DualComma.commaObj (qArr C)).D.comp (f := 𝟙 a) (g := α)
      (qCounit β x) (Opfib.olift (D := (DualComma.commaObj (qArr C)).D) α e)) := by
    have hZ : (⟨B.D.push α b', D2SPush.push α x⟩ : C.total.Ob a') =
        L.obj (Opfib.push (D := (DualComma.commaObj (qArr C)).D) α e) := by
      kernel_exact congrArg (Opfib.push (D := C.total) α) he.symm
    have t1 : L.map ((DualComma.commaObj (qArr C)).D.comp (f := 𝟙 a) (g := α)
        (qCounit β x) (Opfib.olift (D := (DualComma.commaObj (qArr C)).D) α e)) =
        C.total.comp (f := 𝟙 a) (g := α) (L.map (qCounit β x))
          (L.map (Opfib.olift (D := (DualComma.commaObj (qArr C)).D) α e)) := by
      kernel_rfl'
    have t2 : L.map (Opfib.olift (D := (DualComma.commaObj (qArr C)).D) α e) ≍
        Opfib.olift (D := C.total) α (L.obj e) := by
      kernel_rfl'
    have h := total_comp_hcongr hc.symm he.symm hZ
      (r.pullLift_heq_act β x) (congr_arg_heq (Opfib.olift (D := C.total) α) he.symm)
    exact h.trans ((total_comp_hcongr rfl rfl rfl HEq.rfl t2.symm).trans (heq_of_eq t1.symm))
  have hY : (⟨B.D.push α b, @D2SFib.push _ _ _ _ C r.d2sFib' _ _ α _
      (@D2SFib.pull _ _ _ _ C r.d2sFib' _ _ _ β x)⟩ : C.total.Ob a') =
      L.obj (Opfib.push (D := (DualComma.commaObj (qArr C)).D) α c) := by
    kernel_exact (congrArg (Sigma.mk (B.D.push α b)) (r.push_pull α β x).symm).trans
      (congrArg (Opfib.push (D := C.total) α) hc.symm)
  have h₂ : T₂ ≍ L.map ((DualComma.commaObj (qArr C)).D.comp (f := α) (g := 𝟙 a')
      (Opfib.olift (D := (DualComma.commaObj (qArr C)).D) α c)
      (qCounit (B.D.pushMap α β) (D2SPush.push α x))) := by
    kernel_exact total_comp_hcongr hc.symm hY he'.symm
      ((gen (@D2SFib.pull _ _ _ _ C r.d2sFib' _ _ _ β x)).trans
        (congr_arg_heq (Opfib.olift (D := C.total) α) hc.symm))
      (r.pullLift_heq_act (B.D.pushMap α β) (D2SPush.push α x))
  have hT : T₁ ≍ T₂ := by
    kernel_exact h₁.trans ((heq_of_eq hM).trans h₂.symm)
  have hf : T₁.fiber ≍ T₂.fiber := fiber_hcongr rfl rfl hT
  exact eq_of_heq hf

/-- **The split D2SFib of an `R'`-algebra on `q`**: its pushforwards are those of `C`, and its
pullbacks those of the split fibrations over the fibres of `B`. -/
@[instance_reducible]
def splitD2SFib : SplitD2SFib C :=
  @SplitD2SFib.mk _ _ _ _ C r.preSplitD2SFib
    (fun x => eq_of_heq (r.pullLift_id_heq x))
    (fun β γ x => eq_of_heq (r.pullLift_comp_heq β γ x))
    (fun x => SplitD2SPush.pushLift_id x)
    (fun α α' _ x => SplitD2SPush.pushLift_comp α α' x)
    (fun α _ _ β x => r.pushLift_pullLift α β x)

/-- The push half of the split D2SFib of an algebra is that of `C`. -/
theorem splitD2SFib_toSplitD2SPush :
    @SplitD2SFib.toSplitD2SPush _ _ _ _ C r.splitD2SFib = ‹SplitD2SPush C› :=
  rfl

end RAlgStr₂

end OfRAlg

/-! ## The equivalence -/

section Equiv

/-- Composites of heterogeneously equal morphisms between equal objects of a displayed category are
heterogeneously equal. -/
theorem disp_comp_hcongr {D : Displayed.{u, u} A} {a a' a'' : A} {f : a ⟶ a'} {g : a' ⟶ a''}
    {X X' : D.Ob a} {Y Y' : D.Ob a'} {Z Z' : D.Ob a''} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {F : X ⟶[f] Y} {F' : X' ⟶[f] Y'} (hF : F ≍ F') {G : Y ⟶[g] Z} {G' : Y' ⟶[g] Z'}
    (hG : G ≍ G') : F ≫ᵈ G ≍ F' ≫ᵈ G' := by
  subst hX hY hZ
  cases hF
  cases hG
  rfl

/-- **Opcartesian functors over `𝟭 A` are determined by their actions on objects and vertical
morphisms**: every morphism is a chosen lift followed by a vertical morphism, and both preserve
the chosen lifts. -/
theorem opcartesianFunctor_ext_vert {D E : Displayed.{u, u} A} [SplitOpfib D] [SplitOpfib E]
    {H K : OpcartesianFunctor (𝟭 A) D E}
    (hobj : ∀ {a : A} (x : D.Ob a), H.toPre.obj x = K.toPre.obj x)
    (hmap : ∀ {a : A} {x y : D.Ob a} (φ : x ⟶[𝟙 a] y), H.toPre.map φ ≍ K.toPre.map φ) :
    H = K := by
  refine OpcartesianFunctor.ext (DispFunctor.ext hobj fun {a a' f x y} φ => ?_)
  have e : φ = D.olift f x ≫ᵈ D.opcartesianFactor φ :=
    (D.olift_comp_opcartesianFactor φ).symm
  have eH : H.toPre.map φ = E.olift f (H.toPre.obj x) ≫ᵈ H.toPre.map (D.opcartesianFactor φ) :=
    (congrArg H.toPre.map e).trans ((H.toPre.map_comp _ _).trans
      (congrArg (· ≫ᵈ H.toPre.map (D.opcartesianFactor φ)) (H.map_olift f x)))
  have eK : K.toPre.map φ = E.olift f (K.toPre.obj x) ≫ᵈ K.toPre.map (D.opcartesianFactor φ) :=
    (congrArg K.toPre.map e).trans ((K.toPre.map_comp _ _).trans
      (congrArg (· ≫ᵈ K.toPre.map (D.opcartesianFactor φ)) (K.map_olift f x)))
  refine (heq_of_eq eH).trans ((disp_comp_hcongr (hobj x) (congrArg (E.push f) (hobj x))
    (hobj y) (congr_arg_heq (E.olift f) (hobj x)) (hmap (D.opcartesianFactor φ))).trans
      (heq_of_eq eK.symm))

variable {B : SplitOpfibStr₂.{u} A} (C : DoubleDisplayed.{u, u} B.D)

/-- D2SFib structures with the same chosen pullbacks and lifts, pointwise, and the same chosen
pushforwards and lifts are equal. -/
theorem ext' {d d' : D2SFib C}
    (hpull : ∀ {a : A} {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b'),
      @D2SFib.pull _ _ _ _ C d _ _ _ β x = @D2SFib.pull _ _ _ _ C d' _ _ _ β x)
    (hpullLift : ∀ {a : A} {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b'),
      @D2SFib.pullLift _ _ _ _ C d _ _ _ β x ≍ @D2SFib.pullLift _ _ _ _ C d' _ _ _ β x)
    (hpush : @D2SFib.push _ _ _ _ C d = @D2SFib.push _ _ _ _ C d')
    (hpushLift : @D2SFib.pushLift _ _ _ _ C d ≍ @D2SFib.pushLift _ _ _ _ C d') : d = d' := by
  obtain ⟨pull, pullLift, isCart, push, pushLift, isOpcart⟩ := d
  obtain ⟨pull', pullLift', isCart', push', pushLift', isOpcart'⟩ := d'
  obtain rfl : @pull = @pull' := by
    funext a b b' β x
    exact hpull β x
  obtain rfl : @pullLift = @pullLift' := by
    funext a b b' β x
    exact eq_of_heq (hpullLift β x)
  change @push = @push' at hpush
  subst hpush
  change @pushLift ≍ @pushLift' at hpushLift
  obtain rfl := eq_of_heq hpushLift
  obtain rfl : @isCart = @isCart' := by
    funext a b b' β c
    exact Subsingleton.elim _ _
  obtain rfl : @isOpcart = @isOpcart' := by
    funext a a' α b c
    exact Subsingleton.elim _ _
  rfl

/-- The `R'`-algebra structure on `q` of a split D2SFib (`D2SFib/RAlgebra`). -/
def SplitD2SFib.toRAlgStr₂ [SplitD2SFib C] : RAlgStr₂ C :=
  ⟨actHom C, actHom_unit C, actHom_assoc C⟩

variable {C} [SplitD2SPush C]

/-- `R'`-algebra structures with the same action are equal. -/
theorem RAlgStr₂.ext {r r' : RAlgStr₂ C} (h : r.act = r'.act) : r = r' := by
  obtain ⟨act, _, _⟩ := r
  obtain ⟨act', _, _⟩ := r'
  dsimp only at h
  subst h
  rfl

namespace RAlgStr₂

variable (r : RAlgStr₂ C)

/-- The comma category of the projection of `fiberDisp C a`, from the fibre of `B/q`. -/
def commaFrom (a : A) :
    (DualComma.commaObj (qArr C)).D.Fiber a ⥤ ↑(DualComma.commaObj (fiberDisp C a).πArr) where
  obj c := ⟨c.left, (totalTo C a).obj c.right, c.hom⟩
  map ψ := ⟨ψ.left, (totalTo C a).map ψ.right, ψ.w⟩

/-- **The action of the split D2SFib of `r` is that of `r` on vertical morphisms**: both are the
factorizations through the chosen cartesian lifts, by `Fibration.ActData.actMap_splitFib` in the
fibre. -/
theorem actMap_splitD2SFib {a : A} {c c' : QOb C a} (ψ : c ⟶[𝟙 a] c') :
    @actMap A _ B C r.splitD2SFib a a (𝟙 a) c c' ψ ≍ r.act.left.toPre.map ψ := by
  let _ := r.splitD2SFib
  let d := (r.fiberRAlg a).toActData (D := fiberDisp C a)
  let φ := (commaFrom a).map ψ
  have h₁ : @Fibration.actMap _ (fiberDisp C a) d.splitFib _ _ φ ≍ d.L.map φ :=
    d.actMap_splitFib φ
  have h₂ := map_hcongr (totalFrom C a) (d.tot_pull _ _).symm (d.tot_pull _ _).symm h₁
  have h₃ : actMap C ψ = (totalFrom C a).map (@Fibration.actMap _ (fiberDisp C a) d.splitFib _ _ φ)
      := by
    refine actObj_hom_ext C rfl ?_
    kernel_exact (actMap_comp_pullLift C ψ).trans
      (@Fibration.actMap_comp_clift_heq _ (fiberDisp C a) d.splitFib _ _ φ).symm
  kernel_exact (heq_of_eq h₃).trans h₂

/-- **The algebra of the split D2SFib of an algebra is that algebra.** -/
theorem toRAlgStr₂_splitD2SFib : @SplitD2SFib.toRAlgStr₂ _ _ _ C r.splitD2SFib = r := by
  refine RAlgStr₂.ext (Arr.Hom.ext ?_ ?_)
  · refine opcartesianFunctor_ext_vert (fun c => ?_) fun ψ => r.actMap_splitD2SFib ψ
    exact (r.act_obj c.hom c.right.2).symm
  · kernel_exact (congrArg Arr.Hom.right r.unit).symm

end RAlgStr₂

/-- **The split D2SFib of the algebra of a split D2SFib is that D2SFib**: its pullbacks are the
action at `(b, ⟨b', x⟩, β)`, and its cartesian lifts the action at `(β, 𝟙)` (`pull_eq_act`,
`pullLift_eq_act`). -/
theorem splitD2SFib_toRAlgStr₂ (C : DoubleDisplayed.{u, u} B.D) [s : SplitD2SFib C] :
    (SplitD2SFib.toRAlgStr₂ C).splitD2SFib = s := by
  let r := SplitD2SFib.toRAlgStr₂ C
  refine SplitD2SFib.ext (ext' C (fun {a b b'} β x => ?_) (fun {a b b'} β x => ?_) rfl HEq.rfl)
  · have h : (⟨b, pull β x⟩ : C.total.Ob a) = ⟨b, r.pull β x⟩ := r.act_obj β x
    exact (eq_of_heq (Sigma.mk.inj h).2).symm
  · have h := fiber_hcongr (r.act_obj β x).symm (r.act_obj_unit ⟨b', x⟩).symm
      (r.pullLift_heq_act β x)
    exact h.trans (heq_of_eq (pullLift_eq_act C β x))

/-- **D2SFibs are the fibrations in the 2-category of split opfibrations over `A`**: for a split
opfibration half `p` of `C`, the split D2SFib structures on `C` with pushforwards `p` are the
`R'`-algebra structures on the projection `q : C.total ⟶ B` in `SplitOpfibStr₂ A`, for the dual
comma AWFS. -/
def splitD2SFibEquivRAlg (C : DoubleDisplayed.{u, u} B.D) [p : SplitD2SPush C] :
    {s : SplitD2SFib C // @SplitD2SFib.toSplitD2SPush _ _ _ _ C s = p} ≃ RAlgStr₂ C where
  toFun s := s.2 ▸ @SplitD2SFib.toRAlgStr₂ _ _ _ C s.1
  invFun r := ⟨r.splitD2SFib, rfl⟩
  left_inv := by
    rintro ⟨s, h⟩
    subst h
    exact Subtype.ext (splitD2SFib_toRAlgStr₂ C)
  right_inv r := r.toRAlgStr₂_splitD2SFib

end Equiv

end DoubleDisplayed.D2SFib
