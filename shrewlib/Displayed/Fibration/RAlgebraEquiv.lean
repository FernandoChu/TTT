import Displayed.Fibration.RAlgebra
import Displayed.Opfibration.RAlgebraEquiv

/-!
# `R'`-algebras on a projection are split fibrations

The dual of `Opfibration/RAlgebraEquiv`. For a displayed category `D` over `E : Cat.{u, u}`, the
split fibration structures on `D` are the `R'`-algebra structures on its projection
`π : D.Total ⥤ E` for the dual comma AWFS on `Cat`
(`Fibration.splitFibEquiv : SplitFib D ≃ Fibration.RAlgStr E D`). One direction is
`Fibration.SplitFib.toRAlgStr` (`Fibration/RAlgebra`): the action of a split fibration pulls `x`
back along `f`.

## From an action to a split fibration

An action `act : R' π ⟶ π` is a square `(L, R)`, with `R = 𝟙` by the unit law. Its functor
`L : E/π ⥤ D.Total` lies over `E` (`RAlgStr.L_fst`), is a retraction of `L' π : y ↦ (π y, y, 𝟙)`
(`RAlgStr.L_unit`), and satisfies the associativity law `μ ⋙ L = R' act ⋙ L`, where `μ` sends
`(e', (e, x, f), g)` to `(e', x, g ≫ f)` (`compFun`). As for opfibrations, `R' act` is first shown
to be the functor `actComma L`, which transports `g` along the equation `π (L c) = c.left` of the
square (`RAlgStr.commaMap_nAct`), by the universal property of `E/π`. This gives the elementary
form of the action (`ActData`).

From it (`ActData.splitFib`):

* `pull f y` is the action at `(a, y, f)`, transported (`ActData.pull`);
* `clift f y` is the action at `(f, 𝟙) : (a, y, f) ⟶ (a', y, 𝟙)`, transported;
* the factorization of `χ : z ⟶[g ≫ f] y` is the action at `(g, χ) : (a₀, z, 𝟙) ⟶ (a, y, f)`, with
  `lift χ ≫ clift f y = χ` by the unit law, since `(g, χ) ≫ (f, 𝟙) = L' π (g ≫ f, χ)`;
* the factorization is unique: the associativity law at the morphism
  `ζ_c = (𝟙, (f, 𝟙)) : (a, c, 𝟙) ⟶ (a, (x, π x, 𝟙), f)` of `E/R'π`, for `c = (a, x, f)`, whose
  image by `μ` is the identity, is a triangle law of the action, and a morphism `Ψ` into `pull f x`
  is the action at `(Ψ.base, Ψ) ≫ ζ_c`, which only depends on `Ψ ≫ clift f x`
  (`ActData.pull_hom_ext`);
* `pull (𝟙 a) y = y` by the unit law, and `pull (f ≫ g) y = pull f (pull g y)` and the splitting of
  the chosen lifts by the associativity law at `(a, (a', y, g), f) ⟶ (a', (a', y, g), 𝟙)`.

The names are those of `Opfibration/RAlgebraEquiv`, in the namespace `Displayed.Fibration`.
-/

universe u

open CategoryTheory TwoCategory

namespace Displayed.Fibration

open scoped Displayed

/-- Postcomposition with a morphism heterogeneously equal to one between equal objects, after
`eqToHom`, cancels as postcomposition with that morphism. -/
theorem comp_eqToHom_comp_eq' {C : Type*} [Category C] {X X' Y Y' Z : C} (hX : X = X')
    (hY : Y = Y') {u : X ⟶ Y} {u' : X' ⟶ Y'} (hu : u ≍ u') {v₁ v₂ : Z ⟶ X'}
    (h : v₁ ≫ u' = v₂ ≫ u') : v₁ ≫ eqToHom hX.symm ≫ u = v₂ ≫ eqToHom hX.symm ≫ u := by
  subst hX hY
  cases hu
  simpa using h

variable {E : Cat.{u, u}} {D : Displayed.{u, u} E}

/-- Displayed morphisms with equal targets whose morphisms of the total category are
heterogeneously equal are heterogeneously equal: the version of `fiber_heq_of_totalMk_heq` with
varying sources. -/
theorem fiber_heq_of_totalMk_heq' {a a' : E} {f : a ⟶ a'} {x x' : D.Ob a} {y : D.Ob a'}
    (hx : x = x') {φ : x ⟶[f] y} {φ' : x' ⟶[f] y} (h : D.totalMk f φ ≍ D.totalMk f φ') :
    φ ≍ φ' := by
  subst hx
  exact Section.fiber_heq_of_eq (eq_of_heq h)

/-! ## The action on `E/R'π` of a functor over `E` -/

/-- The action `(e, c, g) ↦ (e, L c, g)` of a functor `L : E/π ⥤ D.Total` over `E` on the comma
category `E/R'π` of the triples `(e, c, g : e ⟶ c.left)`. The equation `(L c).1 = c.left` is only
propositional, so `g` is transported along it. -/
def actComma (L : Comma (𝟭 E) D.π ⥤ D.Total) (hL : L ⋙ D.π = Comma.fst (𝟭 E) D.π) :
    Comma (𝟭 E) (Comma.fst (𝟭 E) D.π) ⥤ Comma (𝟭 E) D.π where
  obj X := ⟨X.left, L.obj X.right, X.hom ≫ eqToHom (Functor.congr_obj hL X.right).symm⟩
  map {X Y} Ψ := ⟨Ψ.left, L.map Ψ.right, by
    have h := Functor.congr_hom hL Ψ.right
    have w := Ψ.w
    change (L.map Ψ.right).base = eqToHom _ ≫ Ψ.right.left ≫ eqToHom _ at h
    change Ψ.left ≫ Y.hom = X.hom ≫ Ψ.right.left at w
    change Ψ.left ≫ Y.hom ≫ eqToHom _ = (X.hom ≫ eqToHom _) ≫ (L.map Ψ.right).base
    rw [h, reassoc_of% w]
    kernel_exact (congrArg
      (fun t => X.hom ≫ t ≫ Ψ.right.left ≫ eqToHom (Functor.congr_obj hL Y.right).symm)
      ((eqToHom_trans (Functor.congr_obj hL X.right).symm (Functor.congr_obj hL X.right)).trans
        (eqToHom_refl _ _))).symm⟩
  map_id X := by ext <;> simp
  map_comp Ψ Ψ' := by ext <;> simp

variable (D) in
/-- The first factor `L' π : D.Total ⥤ E/π`, `y ↦ (π y, y, 𝟙)`. -/
def lFun : D.Total ⥤ Comma (𝟭 E) D.π where
  obj y := ⟨y.1, y, 𝟙 y.1⟩
  map k := ⟨k.base, k, rfl⟩

variable (D) in
/-- The multiplication `E/R'π ⥤ E/π` of `R'`, `(e, c, g) ↦ (e, c.right, g ≫ c.hom)`. -/
def compFun : Comma (𝟭 E) (Comma.fst (𝟭 E) D.π) ⥤ Comma (𝟭 E) D.π where
  obj X := ⟨X.left, X.right.right, X.hom ≫ X.right.hom⟩
  map {X Y} Ψ := ⟨Ψ.left, Ψ.right.right, by
    have h₁ := Ψ.right.w
    have h₂ := Ψ.w
    simp only [Functor.id_map, Comma.fst_map] at h₁ h₂ ⊢
    rw [← Category.assoc, h₂, Category.assoc, h₁, Category.assoc]⟩

/-- `L' π` of the dual comma factorization is `lFun`. -/
theorem lMap_toFunctor : (DualComma.lMap D.πArr).toFunctor = lFun D := by
  kernel_rfl'

/-- The multiplication of `R'` at `π` is `compFun`. -/
theorem compMap_toFunctor : (DualComma.compMap D.πArr).toFunctor = compFun D := by
  kernel_rfl'

variable (D) in
/-- An action on the projection of `D` in elementary form: a functor `L : E/π ⥤ D.Total` over `E`,
a retraction of `L' π`, satisfying the associativity law of an `R'`-algebra with `R' L` computed by
`actComma`. -/
structure ActData where
  /-- The action. -/
  L : Comma (𝟭 E) D.π ⥤ D.Total
  fst : L ⋙ D.π = Comma.fst (𝟭 E) D.π
  unit : lFun D ⋙ L = 𝟭 D.Total
  assoc : compFun D ⋙ L = actComma L fst ⋙ L

namespace RAlgStr

variable (a : RAlgStr E D)

/-- An action is the identity on the codomain, by the unit law. -/
theorem act_right : a.act.right = 𝟙 E := by
  kernel_exact congrArg Arr.Hom.right a.unit

/-- An action is a retraction of `L' π`, by the unit law. -/
theorem lMap_comp_act_left : DualComma.lMap D.πArr ≫ a.act.left = 𝟙 _ := by
  kernel_exact congrArg Arr.Hom.left a.unit

/-- The action, as a functor `E/π ⥤ D.Total`. -/
def L : Comma (𝟭 E) D.π ⥤ D.Total :=
  a.act.left.toFunctor

/-- The action lies over `E`, by the equation of its square and the unit law. -/
theorem L_fst : a.L ⋙ D.π = Comma.fst (𝟭 E) D.π :=
  ((Cat.Hom.comp_toFunctor a.act.left D.πArr.hom).symm.trans
    (congrArg Cat.Hom.toFunctor a.act.w)).trans ((Cat.Hom.comp_toFunctor _ _).trans
      (congrArg ((DualComma.rMonad.T.obj D.πArr).hom.toFunctor ⋙ ·)
        (congrArg Cat.Hom.toFunctor a.act_right)))

/-- The action is a retraction of `L' π`, as functors. -/
theorem L_unit : lFun D ⋙ a.L = 𝟭 D.Total :=
  (congrArg (· ⋙ a.L) lMap_toFunctor.symm).trans
    ((Cat.Hom.comp_toFunctor (DualComma.lMap D.πArr) a.act.left).symm.trans
      (congrArg Cat.Hom.toFunctor a.lMap_comp_act_left))

/-- The action, with its codomain component replaced by the identity, which it is. -/
def nAct : DualComma.rMonad.T.obj D.πArr ⟶ D.πArr :=
  ⟨a.act.left, 𝟙 E, by rw [← a.act_right]⟩

/-- An action is its normalization. -/
theorem act_eq : a.act = a.nAct :=
  Arr.Hom.ext rfl a.act_right

/-- **`R'` applied to an action is `actComma`**, by the universal property of `E/π`: their
composites with the legs agree by `rfl`, and their 2-cells, `g` and `g ≫ eqToHom _` at
`(e, c, g)`, up to the transport along `(L c).1 = c.left`. -/
theorem commaMap_nAct : DualComma.commaMap a.nAct = (actComma a.L a.L_fst).toCatHom := by
  have hl : DualComma.commaMap a.nAct ≫ (HasCommas.commaCone (𝟙 D.πArr.cod) D.πArr.hom).left =
      (actComma a.L a.L_fst).toCatHom ≫
        (HasCommas.commaCone (𝟙 D.πArr.cod) D.πArr.hom).left := by
    kernel_rfl'
  have hr : DualComma.commaMap a.nAct ≫ (HasCommas.commaCone (𝟙 D.πArr.cod) D.πArr.hom).right =
      (actComma a.L a.L_fst).toCatHom ≫
        (HasCommas.commaCone (𝟙 D.πArr.cod) D.πArr.hom).right := by
    kernel_rfl'
  refine (HasCommas.isComma (𝟙 D.πArr.cod) D.πArr.hom).ext (Comma.ext_heq hl hr ?_)
  refine Cat.hom₂_hext (by kernel_exact congrArg (· ≫ 𝟙 D.πArr.cod) hl)
    (by kernel_exact congrArg (· ≫ D.πArr.hom) hr) fun X => ?_
  kernel_exact (comp_eqToHom_heq X.hom (Functor.congr_obj a.L_fst X.right).symm).symm

/-- The associativity law of an action, with `R' act` computed by `actComma`. -/
theorem L_assoc : compFun D ⋙ a.L = actComma a.L a.L_fst ⋙ a.L := by
  have h : DualComma.compMap D.πArr ≫ a.act.left = DualComma.commaMap a.nAct ≫ a.act.left := by
    have e := a.assoc
    rw [a.act_eq] at e
    kernel_exact congrArg Arr.Hom.left e
  rw [a.commaMap_nAct] at h
  exact (congrArg (· ⋙ a.L) compMap_toFunctor.symm).trans ((Cat.Hom.comp_toFunctor _ _).symm.trans
    ((congrArg Cat.Hom.toFunctor h).trans (Cat.Hom.comp_toFunctor _ _)))

/-- The elementary form of an `R'`-algebra structure. -/
def toActData : ActData D :=
  ⟨a.L, a.L_fst, a.L_unit, a.L_assoc⟩

end RAlgStr

/-! ## The split fibration of an action -/

namespace ActData

variable (d : ActData D)

/-- The action lies over `E`, on objects. -/
theorem fst_obj (c : Comma (𝟭 E) D.π) : (d.L.obj c).1 = c.left :=
  Functor.congr_obj d.fst c

/-- The action lies over `E`, on morphisms. -/
theorem base_map {c c' : Comma (𝟭 E) D.π} (φ : c ⟶ c') : (d.L.map φ).base ≍ φ.left :=
  Functor.hcongr_hom d.fst φ

/-- The unit law, on objects. -/
theorem unit_obj (y : D.Total) : d.L.obj ((lFun D).obj y) = y :=
  Functor.congr_obj d.unit y

/-- The unit law, on morphisms. -/
theorem unit_map {y y' : D.Total} (k : y ⟶ y') : d.L.map ((lFun D).map k) ≍ k :=
  Functor.hcongr_hom d.unit k

/-- The pullback of `y` along `f`, the action at `(a, y, f)`. -/
def pull {a a' : E} (f : a ⟶ a') (y : D.Ob a') : D.Ob a :=
  cast (congrArg D.Ob (d.fst_obj (commaMk D f y))) (d.L.obj (commaMk D f y)).2

/-- The action at `(a, y, f)` is the pullback of `y` along `f`. -/
theorem tot_pull {a a' : E} (f : a ⟶ a') (y : D.Ob a') :
    d.L.obj (commaMk D f y) = D.tot (d.pull f y) :=
  Sigma.ext (d.fst_obj _) (cast_heq _ _).symm

/-- The chosen lift of `f` at `y`, the action at `(f, 𝟙) : (a, y, f) ⟶ (a', y, 𝟙)`. -/
def clift {a a' : E} (f : a ⟶ a') (y : D.Ob a') : d.pull f y ⟶[f] y :=
  D.homOfEq (d.L.map (commaCounitHom D f y)) (d.tot_pull f y) (d.unit_obj (D.tot y))
    (d.base_map _)

/-- The morphism `(g, χ) : (a₀, z, 𝟙) ⟶ (a, y, f)` of `E/π`, for `χ : z ⟶[g ≫ f] y`. -/
def liftHom {a₀ a a' : E} (f : a ⟶ a') (y : D.Ob a') (g : a₀ ⟶ a) {z : D.Ob a₀}
    (χ : z ⟶[g ≫ f] y) : (⟨a₀, D.tot z, 𝟙 a₀⟩ : Comma (𝟭 E) D.π) ⟶ commaMk D f y :=
  ⟨g, D.totalMk (g ≫ f) χ, rfl⟩

/-- The factorization of `χ : z ⟶[g ≫ f] y` through the chosen lift, the action at
`(g, χ) : (a₀, z, 𝟙) ⟶ (a, y, f)`. -/
def lift {a₀ a a' : E} (f : a ⟶ a') (y : D.Ob a') (g : a₀ ⟶ a) {z : D.Ob a₀}
    (χ : z ⟶[g ≫ f] y) : z ⟶[g] d.pull f y :=
  D.homOfEq (d.L.map (liftHom f y g χ)) (d.unit_obj (D.tot z)) (d.tot_pull f y) (d.base_map _)

/-- The chosen lift is the action at `(f, 𝟙)`, up to the transports. -/
theorem totalMk_clift {a a' : E} (f : a ⟶ a') (y : D.Ob a') :
    D.totalMk f (d.clift f y) ≍ d.L.map (commaCounitHom D f y) :=
  totalMk_homOfEq _ _ _ _

/-- **The factorization law**: `lift χ ≫ clift f y = χ`, by the unit law, since `(g, χ) ≫ (f, 𝟙)`
is `L' π` applied to `(g ≫ f, χ)`. -/
theorem lift_comp_clift {a₀ a a' : E} (f : a ⟶ a') (y : D.Ob a') (g : a₀ ⟶ a) {z : D.Ob a₀}
    (χ : z ⟶[g ≫ f] y) : d.lift f y g χ ≫ᵈ d.clift f y = χ := by
  have e₁ : D.totalMk g (d.lift f y g χ) ≫ D.totalMk f (d.clift f y) ≍
      d.L.map (liftHom f y g χ) ≫ d.L.map (commaCounitHom D f y) :=
    comp_heq_comp (d.unit_obj _).symm (d.tot_pull f y).symm (d.unit_obj _).symm
      (totalMk_homOfEq _ _ _ _) (totalMk_homOfEq _ _ _ _)
  have e₂ : liftHom f y g χ ≫ commaCounitHom D f y = (lFun D).map (D.totalMk (g ≫ f) χ) :=
    Comma.hom_ext _ _ rfl rfl
  have e₃ : d.L.map (liftHom f y g χ) ≫ d.L.map (commaCounitHom D f y) ≍ D.totalMk (g ≫ f) χ :=
    (heq_of_eq ((d.L.map_comp _ _).symm.trans (congrArg d.L.map e₂))).trans (d.unit_map _)
  exact eq_of_heq (Section.fiber_heq_of_eq (eq_of_heq (e₁.trans e₃)))

/-! ### Uniqueness of factorizations, from the associativity law -/

/-- The morphism `ζ_c = (𝟙, (f, 𝟙)) : (a, c, 𝟙) ⟶ (a, (x, π x, 𝟙), f)` of `E/R'π`, for
`c = (a, x, f)`. -/
def zeta (c : Comma (𝟭 E) D.π) :
    (⟨c.left, c, 𝟙 c.left⟩ : Comma (𝟭 E) (Comma.fst (𝟭 E) D.π)) ⟶
      ⟨c.left, (lFun D).obj c.right, c.hom⟩ :=
  ⟨𝟙 c.left, ⟨c.hom, 𝟙 c.right, rfl⟩, rfl⟩

/-- `μ ζ_c` is the identity of `c`. -/
theorem L_map_compFun_zeta (c : Comma (𝟭 E) D.π) :
    d.L.map ((compFun D).map (zeta c)) ≍ 𝟙 (d.L.obj c) := by
  have e : (compFun D).map (zeta c) = 𝟙 c :=
    Comma.hom_ext _ _ rfl rfl
  exact heq_of_eq ((congrArg d.L.map e).trans (d.L.map_id c))

/-- A triangle law of the action: it sends `ζ_c`, mapped by `R' act`, to the identity. -/
theorem L_map_actComma_zeta (c : Comma (𝟭 E) D.π) :
    d.L.map ((actComma d.L d.fst).map (zeta c)) ≍ 𝟙 (d.L.obj c) :=
  (Functor.hcongr_hom d.assoc (zeta c)).symm.trans (d.L_map_compFun_zeta c)

/-- `R' act` at `(a, c, 𝟙)` is `L' π (act c)`, up to the transport of its domain component. -/
theorem actComma_obj_src (c : Comma (𝟭 E) D.π) :
    (actComma d.L d.fst).obj ⟨c.left, c, 𝟙 c.left⟩ = (lFun D).obj (d.L.obj c) :=
  Comma.ext_heq (d.fst_obj c).symm rfl
    (((heq_of_eq (Category.id_comp (eqToHom (d.fst_obj c).symm))).trans (eqToHom_heq_id' _)).trans
      (id_heq_id (d.fst_obj c).symm))

/-- The morphism `(Ψ.base, Ψ) : (π w, w, 𝟙) ⟶ (a, L c, 𝟙)` of `E/π`, for `Ψ : w ⟶ L c`. -/
def thetaHom (c : Comma (𝟭 E) D.π) {w : D.Total} (Ψ : w ⟶ d.L.obj c) :
    (lFun D).obj w ⟶ (actComma d.L d.fst).obj ⟨c.left, c, 𝟙 c.left⟩ :=
  ⟨Ψ.base ≫ eqToHom (d.fst_obj c), Ψ, by
    kernel_exact congrArg (Ψ.base ≫ ·)
      ((eqToHom_trans (d.fst_obj c) (d.fst_obj c).symm).trans (eqToHom_refl _ _))⟩

/-- `(Ψ.base, Ψ)` is `L' π Ψ`, up to the transports. -/
theorem thetaHom_heq (c : Comma (𝟭 E) D.π) {w : D.Total} (Ψ : w ⟶ d.L.obj c) :
    d.thetaHom c Ψ ≍ (lFun D).map Ψ :=
  Comma.hom_hext rfl (d.actComma_obj_src c) (comp_eqToHom_heq _ _) HEq.rfl

/-- The morphism `(Ψ.base, Ψ) ≫ ζ_c` of `E/π`, whose image by the action is `Ψ`. -/
def theta (c : Comma (𝟭 E) D.π) {w : D.Total} (Ψ : w ⟶ d.L.obj c) :
    (lFun D).obj w ⟶ (actComma d.L d.fst).obj ⟨c.left, (lFun D).obj c.right, c.hom⟩ :=
  d.thetaHom c Ψ ≫ (actComma d.L d.fst).map (zeta c)

/-- **The action sends `(Ψ.base, Ψ) ≫ ζ_c` to `Ψ`**, by the triangle law and the unit law. -/
theorem L_map_theta (c : Comma (𝟭 E) D.π) {w : D.Total} (Ψ : w ⟶ d.L.obj c) :
    d.L.map (d.theta c Ψ) ≍ Ψ := by
  have h₁ : d.L.map (d.thetaHom c Ψ) ≍ Ψ :=
    (Functor.map_heq' d.L rfl (d.actComma_obj_src c) (d.thetaHom_heq c Ψ)).trans (d.unit_map Ψ)
  have h₃ := comp_heq_comp (d.unit_obj _)
    ((congrArg d.L.obj (d.actComma_obj_src c)).trans (d.unit_obj _))
    (Functor.congr_obj d.assoc _).symm h₁ (d.L_map_actComma_zeta c)
  kernel_exact h₃

/-- Morphisms into the action at `c` are determined by their composites with the action at
`(f, 𝟙)` and by their bases. -/
theorem hom_ext_of_counit (c : Comma (𝟭 E) D.π) {w : D.Total} {Ψ₁ Ψ₂ : w ⟶ d.L.obj c}
    (hl : Ψ₁ ≫ d.L.map (zeta c).right = Ψ₂ ≫ d.L.map (zeta c).right)
    (hb : Ψ₁.base = Ψ₂.base) : Ψ₁ = Ψ₂ := by
  have e : d.theta c Ψ₁ = d.theta c Ψ₂ :=
    Comma.hom_ext _ _ (by kernel_exact congrArg (· ≫ eqToHom (d.fst_obj c) ≫ 𝟙 c.left) hb) hl
  exact eq_of_heq ((d.L_map_theta c Ψ₁).symm.trans
    ((heq_of_eq (congrArg d.L.map e)).trans (d.L_map_theta c Ψ₂)))

/-- **Uniqueness of factorizations**: morphisms into `pull f y` are determined by their composites
with the chosen lift. -/
theorem pull_hom_ext {a₀ a a' : E} {f : a ⟶ a'} {y : D.Ob a'} {g : a₀ ⟶ a} {z : D.Ob a₀}
    {ψ₁ ψ₂ : z ⟶[g] d.pull f y} (h : ψ₁ ≫ᵈ d.clift f y = ψ₂ ≫ᵈ d.clift f y) : ψ₁ = ψ₂ := by
  have key : D.totalMk g ψ₁ ≫ eqToHom (d.tot_pull f y).symm =
      D.totalMk g ψ₂ ≫ eqToHom (d.tot_pull f y).symm :=
    d.hom_ext_of_counit (commaMk D f y)
      (comp_eqToHom_comp_eq' (u := d.L.map (commaCounitHom D f y))
        (u' := D.totalMk f (d.clift f y)) (d.tot_pull f y) (d.unit_obj (D.tot y))
        (d.totalMk_clift f y).symm (congrArg (D.totalMk (g ≫ f)) h)) rfl
  exact eq_of_heq (Section.fiber_heq_of_eq ((cancel_mono _).1 key))

/-- **The cloven fibration of an action**: the chosen pullback of `y` along `f` is the action at
`(a, y, f)`, and the chosen lift its action at `(f, 𝟙)`, cartesian by the triangle law, which
comes from the associativity law. -/
@[instance_reducible]
def fib : Fib D where
  pull f y := d.pull f y
  clift f y := d.clift f y
  isCartesianClift f y :=
    { lift := fun g _ χ => d.lift f y g χ
      lift_fac := fun g _ χ => d.lift_comp_clift f y g χ
      lift_uniq := fun _ hψ => d.pull_hom_ext (hψ.trans (d.lift_comp_clift f y _ _).symm) }

/-! ### The splitting laws, from the unit and associativity laws -/

/-- `pull (𝟙 a) y = y`, by the unit law. -/
theorem pull_id {a : E} (y : D.Ob a) : d.pull (𝟙 a) y = y :=
  cast_snd_eq (d.fst_obj _) (d.unit_obj (D.tot y))

/-- `R' act` at `(a₀, (a, y, f), g)` is `(a₀, pull f y, g)`. -/
theorem actComma_obj_commaMk {a₀ a a' : E} (f : a ⟶ a') (y : D.Ob a') (g : a₀ ⟶ a) :
    (actComma d.L d.fst).obj ⟨a₀, commaMk D f y, g⟩ = commaMk D g (d.pull f y) :=
  Comma.ext_heq rfl (d.tot_pull f y) (comp_eqToHom_heq _ _)

/-- The action at `(a₀, y, g ≫ f)` is at `(a₀, pull f y, g)`, by the associativity law. -/
theorem L_obj_commaMk_comp {a₀ a a' : E} (g : a₀ ⟶ a) (f : a ⟶ a') (y : D.Ob a') :
    d.L.obj (commaMk D (g ≫ f) y) = d.L.obj (commaMk D g (d.pull f y)) :=
  (Functor.congr_obj d.assoc ⟨a₀, commaMk D f y, g⟩).trans
    (congrArg d.L.obj (d.actComma_obj_commaMk f y g))

/-- `pull (g ≫ f) y = pull g (pull f y)`, by the associativity law. -/
theorem pull_comp {a₀ a a' : E} (g : a₀ ⟶ a) (f : a ⟶ a') (y : D.Ob a') :
    d.pull (g ≫ f) y = d.pull g (d.pull f y) :=
  cast_snd_congr (d.L_obj_commaMk_comp g f y) (d.fst_obj _) (d.fst_obj _)

/-- The pre-split fibration of an action. -/
@[instance_reducible]
def preSplitFib : PreSplitFib D :=
  @PreSplitFib.mk _ _ D d.fib (fun y => d.pull_id y) (fun g f y => d.pull_comp g f y)

/-- `clift (𝟙 a) y = 𝟙`, up to `pull (𝟙 a) y = y`. -/
theorem clift_id_heq {a : E} (y : D.Ob a) : @Fib.clift _ _ D d.fib _ _ (𝟙 a) y ≍ 𝟙ᵈ y := by
  have e : commaCounitHom D (𝟙 a) y = 𝟙 ((lFun D).obj (D.tot y)) :=
    Comma.hom_ext _ _ rfl rfl
  have h : D.totalMk (𝟙 a) (d.clift (𝟙 a) y) ≍ D.totalMk (𝟙 a) (𝟙ᵈ y) :=
    (d.totalMk_clift (𝟙 a) y).trans ((heq_of_eq ((congrArg d.L.map e).trans (d.L.map_id _))).trans
      (id_heq_id (d.unit_obj (D.tot y))))
  exact (fiber_heq_of_totalMk_heq' (d.pull_id y) h)

/-- The morphism `(g, 𝟙) : (a₀, (a, y, f), g) ⟶ (a, (a, y, f), 𝟙)` of `E/R'π`. -/
def compCounitHom {a₀ a a' : E} (g : a₀ ⟶ a) (f : a ⟶ a') (y : D.Ob a') :
    (⟨a₀, commaMk D f y, g⟩ : Comma (𝟭 E) (Comma.fst (𝟭 E) D.π)) ⟶ ⟨a, commaMk D f y, 𝟙 a⟩ :=
  ⟨g, 𝟙 _, rfl⟩

/-- The action at `μ (g, 𝟙)`, the morphism `(g, 𝟙) : (a₀, y, g ≫ f) ⟶ (a, y, f)`, is the chosen
lift of `g` at `pull f y`, by the associativity law. -/
theorem L_map_compFun_compCounitHom {a₀ a a' : E} (g : a₀ ⟶ a) (f : a ⟶ a') (y : D.Ob a') :
    d.L.map ((compFun D).map (compCounitHom g f y)) ≍ D.totalMk g (d.clift g (d.pull f y)) := by
  have htgt : (actComma d.L d.fst).obj ⟨a, commaMk D f y, 𝟙 a⟩ =
      (⟨a, D.tot (d.pull f y), 𝟙 a⟩ : Comma (𝟭 E) D.π) :=
    Comma.ext_heq rfl (d.tot_pull f y)
      ((heq_of_eq (Category.id_comp (eqToHom (d.fst_obj (commaMk D f y)).symm))).trans
        (eqToHom_heq_id' _))
  have h₂ : (actComma d.L d.fst).map (compCounitHom g f y) ≍ commaCounitHom D g (d.pull f y) :=
    Comma.hom_hext (d.actComma_obj_commaMk f y g) htgt HEq.rfl
      ((heq_of_eq (d.L.map_id _)).trans (id_heq_id (d.tot_pull f y)))
  exact (Functor.hcongr_hom d.assoc (compCounitHom g f y)).trans
    ((Functor.map_heq' d.L (d.actComma_obj_commaMk f y g) htgt h₂).trans
      (d.totalMk_clift g (d.pull f y)).symm)

/-- `clift (g ≫ f) y = clift g (pull f y) ≫ clift f y`, up to
`pull (g ≫ f) y = pull g (pull f y)`. -/
theorem clift_comp_heq {a₀ a a' : E} (g : a₀ ⟶ a) (f : a ⟶ a') (y : D.Ob a') :
    @Fib.clift _ _ D d.fib _ _ (g ≫ f) y ≍
      @Fib.clift _ _ D d.fib _ _ g (@Fib.pull _ _ D d.fib _ _ f y) ≫ᵈ
        @Fib.clift _ _ D d.fib _ _ f y := by
  have e : commaCounitHom D (g ≫ f) y =
      (compFun D).map (compCounitHom g f y) ≫ commaCounitHom D f y :=
    Comma.hom_ext _ _ rfl rfl
  have h : D.totalMk (g ≫ f) (d.clift (g ≫ f) y) ≍
      D.totalMk g (d.clift g (d.pull f y)) ≫ D.totalMk f (d.clift f y) :=
    (d.totalMk_clift (g ≫ f) y).trans ((heq_of_eq ((congrArg d.L.map e).trans
      (d.L.map_comp _ _))).trans (comp_heq_comp
        ((d.L_obj_commaMk_comp g f y).trans (d.tot_pull g (d.pull f y))) (d.tot_pull f y)
        (d.unit_obj (D.tot y)) (d.L_map_compFun_compCounitHom g f y)
        (d.totalMk_clift f y).symm))
  exact fiber_heq_of_totalMk_heq' (d.pull_comp g f y) h

/-- **The split fibration of an action.** -/
@[instance_reducible]
def splitFib : SplitFib D :=
  @SplitFib.mk _ _ D d.preSplitFib (fun y => eq_of_heq (d.clift_id_heq y))
    (fun g f y => eq_of_heq (d.clift_comp_heq g f y))

/-- The action of the split fibration of an action is that action. -/
theorem actMap_splitFib {c c' : Comma (𝟭 E) D.π} (φ : c ⟶ c') :
    @actMap E D d.splitFib c c' φ ≍ d.L.map φ := by
  let _ := d.splitFib
  have hc : d.L.obj c = actObj D c := d.tot_pull c.hom c.right.2
  have hc' : d.L.obj c' = actObj D c' := d.tot_pull c'.hom c'.right.2
  let G : actObj D c ⟶ actObj D c' := eqToHom hc.symm ≫ d.L.map φ ≫ eqToHom hc'
  have hG : G ≍ d.L.map φ :=
    (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  have e : φ ≫ commaCounitHom D c'.hom c'.right.2 =
      commaCounitHom D c.hom c.right.2 ≫ (lFun D).map φ.right :=
    Comma.hom_ext _ _ φ.w rfl
  have h₁ : G ≫ D.totalMk c'.hom (d.clift c'.hom c'.right.2) ≍
      D.totalMk c.hom (d.clift c.hom c.right.2) ≫ φ.right :=
    (comp_heq_comp hc.symm hc'.symm (d.unit_obj _).symm hG (d.totalMk_clift _ _)).trans
      ((heq_of_eq (((d.L.map_comp _ _).symm.trans (congrArg d.L.map e)).trans
        (d.L.map_comp _ _))).trans (comp_heq_comp hc (d.unit_obj _) (d.unit_obj _)
          (d.totalMk_clift _ _).symm (d.unit_map φ.right)))
  refine (heq_of_eq (actObj_hom_ext D (F := actMap D φ) (G := G)
    (eq_of_heq ((d.base_map φ).symm.trans (base_heq_of_heq hc hc' hG.symm))) ?_)).trans hG
  exact (actMap_comp_clift_heq D φ).trans (Section.fiber_heq_of_eq (eq_of_heq h₁)).symm

end ActData

/-! ## The equivalence -/

variable (D) in
/-- `R'`-algebra structures with the same action are equal. -/
theorem RAlgStr.ext {a b : RAlgStr E D} (h : a.act = b.act) : a = b := by
  obtain ⟨act, _, _⟩ := a
  obtain ⟨act', _, _⟩ := b
  dsimp only at h
  subst h
  rfl

variable (D) in
/-- **The split fibration structures on `D` are the `R'`-algebra structures on its projection**,
for the dual comma AWFS. -/
def splitFibEquiv : SplitFib D ≃ RAlgStr E D where
  toFun := SplitFib.toRAlgStr D
  invFun a := a.toActData.splitFib
  left_inv s := by
    let d := (SplitFib.toRAlgStr D s).toActData
    refine SplitFib.ext' D _ s (fun {a a'} f y => ?_) (fun {a a'} f y => ?_)
    · kernel_exact cast_eq (congrArg D.Ob (Eq.refl a))
        (@Fib.pull _ _ D s.toPreSplitFib.toFib _ _ f y)
    · kernel_exact (homOfEq_heq (d.L.map (commaCounitHom D f y)) (d.tot_pull f y)
        (d.unit_obj (D.tot y)) (d.base_map _)).trans
          (heq_of_eq (@actMap_commaCounitHom_fiber E D s _ _ f y))
  right_inv a := by
    refine RAlgStr.ext D (Arr.Hom.ext (Cat.Hom.ext (Functor.hext (fun c => ?_)
      fun c c' φ => a.toActData.actMap_splitFib φ)) a.act_right.symm)
    exact (a.toActData.tot_pull c.hom c.right.2).symm

end Displayed.Fibration
