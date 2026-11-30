import Displayed.Displayed.Codomain
import Displayed.Fibration.Basic
import Mathlib.CategoryTheory.Profunctor.Bicategory
import Rules.Bicategory
import Rules.Functor

/-!
# Lax normal functors into profunctors, `IProf`

`IProf` (indexed profunctors) is the straightened counterpart of `DisplayedCat`
(`Displayed/Displayed/DisplayedCat.lean`): by Bénabou's correspondence, a category displayed over
`A` is a lax normal functor from `Aᵒᵖ` to the bicategory of profunctors, and the straightening
equivalence `IProf ≃ DisplayedCat` of this folder makes this precise. It plays the role that
`ICatLax`, the functors into `Cat`, plays for (op)fibrations.

The bicategory of profunctors is Mathlib's `ProfCat`, whose 1-cells `X ⟶ Y` are the profunctors
`X ⥤ Yᵒᵖ ⥤ Type u` (`Profunctor X Y`), functors `X × Yᵒᵖ → Set` as in the paper. They compose by
the coend, a quotient. A lax normal functor `F : StrictlyUnitaryLaxFunctor (LocallyDiscrete Aᵒᵖ)
ProfCat` gives, for each `f : c ⟶ c'`, a profunctor `prof F f : F.obj ⟨op c'⟩ ⟶ F.obj ⟨op c⟩`,
whose elements `Elem F f x y` from `x` over `c` to `y` over `c'` are those of `(prof F f).obj y`
at `op x`. Its composition constraint acts on elements as
`mul : Elem F f x y → Elem F g y z → Elem F (f ≫ g) x z`, on the class of `(v, u)`. With the rules
of `Rules.Bicategory`, `Elem F (𝟙 c) x y` is `x ⟶ y` on the nose, as the identity of `ProfCat` is
the Yoneda profunctor, and `mul` satisfies the unit and associativity laws (`id_mul`, `mul_id`,
`mul_assoc`). On elements over identities, it is the composition of the fibers (`mul_eq_comp`)
and their actions on the profunctors (`lmap_eq_mul`, `rmap_eq_mul`), by naturality of the
composition constraint. So a lax normal functor is determined by its categories, its elements and
`mul` (`LaxNormal.ext`).

Over a small category `A`, the objects of `IProf` are the lax normal functors
`F : StrictlyUnitaryLaxFunctor (LocallyDiscrete Aᵒᵖ) ProfCat` (`LaxNormal A`). A morphism over
`u : A ⟶ B` from `F` to `G : LaxNormal B` is a lax transformation from `F` to `G` restricted along
`u`, whose components are the representable profunctors of functors
`F.obj ⟨op a⟩ ⥤ G.obj ⟨op (u a)⟩`. By Yoneda, such a transformation amounts to (`ReprHom`)

* the component functors, recorded by their action `obj` on objects, and
* maps `map : Elem F f x y → Elem G (u f) (obj x) (obj y)` (the 2-cells of the transformation,
  evaluated at identities),

such that `map` preserves the units (`map_id`: by normality `Elem F (𝟙 a) x y` is `x ⟶ y`, so
this is also the action of the component functors on morphisms) and the composition constraints
(`map_mul`). Naturality of `map` in `x` and `y` follows from `map_mul`, since the actions of
`prof F (𝟙 a)` on `prof F f` are instances of the composition constraint.

`IProf` is a category displayed over `Cat`, with laws holding by `rfl` (`map_id` and
`map_mul` are rewrite rules). Mathlib's `Functor.map_id` and `Functor.map_comp` are rules too, so
the pullback `IProf.pullback u G` of `G` along `u` satisfies
`IProf.pullback (v ⋙ u) G = IProf.pullback v (IProf.pullback u G)` by `rfl`. The morphism
`IProf.pullback u G ⟶[u] G` given by identities is cartesian, and these lifts make `IProf` a split
fibration (a `SplitFib` instance).

`IProf`, its objects `LaxNormal A` and its morphisms `ReprHom` are in the namespace `Displayed`,
with the other categories displayed over `Cat`; the elements of lax normal functors (`prof`, `Elem`,
`mul` and their laws) are in `Displayed.Straightening`.
-/

universe u v₁ u₁

namespace Displayed

open CategoryTheory Bicategory Opposite

open scoped Displayed

/-! ## Lax normal functors into `ProfCat`, on elements -/

/-- Lax normal functors from `Aᵒᵖ` to the bicategory of categories and profunctors. -/
abbrev LaxNormal (A : Cat.{v₁, u₁}) : Type (max (u + 1) u₁ v₁) :=
  StrictlyUnitaryLaxFunctor (LocallyDiscrete Aᵒᵖ) ProfCat.{u, u}

namespace Straightening

section LaxNormal

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete Cᵒᵖ) ProfCat.{u, u}}

/-- The profunctor `F.map f.op : F.obj ⟨op c'⟩ ⟶ F.obj ⟨op c⟩` of `f : c ⟶ c'`. -/
abbrev prof (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete Cᵒᵖ) ProfCat.{u, u}) {c c' : C}
    (f : c ⟶ c') : F.obj ⟨op c'⟩ ⟶ F.obj ⟨op c⟩ :=
  F.map f.op.toLoc

/-- The elements of `prof F f` from `x` over `c` to `y` over `c'`, those of `(prof F f).obj y` at
`op x`. -/
abbrev Elem (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete Cᵒᵖ) ProfCat.{u, u}) {c c' : C}
    (f : c ⟶ c') (x : F.obj ⟨op c⟩) (y : F.obj ⟨op c'⟩) : Type u :=
  ((prof F f).obj y).obj (op x)

/-- Normality: the elements of `prof F (𝟙 c)` are the morphisms of `F.obj ⟨op c⟩`,
definitionally. -/
theorem elem_id (c : C) (x y : F.obj ⟨op c⟩) : Elem F (𝟙 c) x y = (x ⟶ y) :=
  rfl

/-- The composition constraint `F.mapComp g.op f.op` of `F`, on the class of `(v, u)`. -/
abbrev mul {c c' c'' : C} {f : c ⟶ c'} {g : c' ⟶ c''} {x : F.obj ⟨op c⟩} {y : F.obj ⟨op c'⟩}
    {z : F.obj ⟨op c''⟩} (u : Elem F f x y) (v : Elem F g y z) : Elem F (f ≫ g) x z :=
  ((F.mapComp g.op.toLoc f.op.toLoc).app z).app (op x) (Quot.mk _ ⟨y, v, u⟩)

/-- The left unit law of `mul`, from the right unitor law of `F` (`Aᵒᵖ` reverses the order). -/
theorem id_mul {c c' : C} (f : c ⟶ c') {x : F.obj ⟨op c⟩} {y : F.obj ⟨op c'⟩}
    (v : Elem F f x y) : mul (f := 𝟙 c) (𝟙 x) v = v :=
  (congrArg (fun η => (η.app y).app (op x) v) (F.map₂_rightUnitor f.op.toLoc)).symm

/-- The right unit law of `mul`, from the left unitor law of `F`. -/
theorem mul_id {c c' : C} (f : c ⟶ c') {x : F.obj ⟨op c⟩} {y : F.obj ⟨op c'⟩}
    (u : Elem F f x y) : mul (g := 𝟙 c') u (𝟙 y) = u :=
  (congrArg (fun η => (η.app y).app (op x) u) (F.map₂_leftUnitor f.op.toLoc)).symm

/-- Associativity of `mul`, from the associator law of `F`, on the class of `((t, v), u)`. -/
theorem mul_assoc {c₀ c₁ c₂ c₃ : C} (f : c₀ ⟶ c₁) (g : c₁ ⟶ c₂) (h : c₂ ⟶ c₃)
    {x : F.obj ⟨op c₀⟩} {y : F.obj ⟨op c₁⟩} {z : F.obj ⟨op c₂⟩} {w : F.obj ⟨op c₃⟩}
    (u : Elem F f x y) (v : Elem F g y z) (t : Elem F h z w) :
    mul (mul u v) t = mul u (mul v t) :=
  (congrArg (fun η => (η.app w).app (op x) (Quot.mk _ ⟨y, Quot.mk _ ⟨z, t, v⟩, u⟩))
    (F.map₂_associator h.op.toLoc g.op.toLoc f.op.toLoc)).symm

/-- The action of `F.obj ⟨op c⟩` on `prof F f` by precomposition is the composition constraint,
by its naturality. -/
theorem lmap_eq_mul {c c' : C} (f : c ⟶ c') {x x' : F.obj ⟨op c⟩} {y : F.obj ⟨op c'⟩}
    (k : x' ⟶ x) (v : Elem F f x y) : ((prof F f).obj y).map k.op v = mul (f := 𝟙 c) k v :=
  (congrArg (((prof F f).obj y).map k.op) (id_mul f v)).symm.trans
    (NatTrans.naturality_apply ((F.mapComp f.op.toLoc (𝟙 c).op.toLoc).app y) k.op
      (Quot.mk _ ⟨x, v, 𝟙 x⟩)).symm

/-- The action of `F.obj ⟨op c'⟩` on `prof F f` by postcomposition is the composition
constraint. The action of the coend on `(𝟙 y, u)` applies `(prof F f).obj y` to `(𝟙 x).op`, which
the rules do not see as an identity without `Rules.Opposite`; it is rewritten to `𝟙 (op x)` here,
as `Rules.Opposite` would slow down the files that import this one. -/
theorem rmap_eq_mul {c c' : C} (f : c ⟶ c') {x : F.obj ⟨op c⟩} {y y' : F.obj ⟨op c'⟩}
    (k : y ⟶ y') (u : Elem F f x y) : ((prof F f).map k).app (op x) u = mul (g := 𝟙 c') u k :=
  (congrArg (((prof F f).map k).app (op x)) (mul_id f u)).symm.trans
    ((congrArg (fun η => η.app (op x) (Quot.mk _ ⟨y, 𝟙 y, u⟩))
      ((F.mapComp (𝟙 c').op.toLoc f.op.toLoc).naturality k)).symm.trans
    (congrArg (fun s => mul (g := 𝟙 c') s k)
      (by rw [show (𝟙 x).op = 𝟙 (op x) from rfl]; rfl :
        ((prof F f).obj y).map (𝟙 x).op u = u)))

/-- On the fibre over `c`, `mul` is the composition of `F.obj ⟨op c⟩`. -/
theorem mul_eq_comp {c : C} {x y z : F.obj ⟨op c⟩} (h : x ⟶ y) (h' : y ⟶ z) :
    mul (f := 𝟙 c) (g := 𝟙 c) h h' = h ≫ h' :=
  (lmap_eq_mul (𝟙 c) h h').symm

end LaxNormal

/-- Morphisms in `Type` between equal types are heterogeneously equal if they send
heterogeneously equal elements to heterogeneously equal elements. -/
private theorem typeHom_hext {S S' T T' : Type u} (hS : S = S') (hT : T = T') {φ : S ⟶ T}
    {φ' : S' ⟶ T'} (h : ∀ s s', s ≍ s' → φ s ≍ φ' s') : φ ≍ φ' := by
  subst hS hT
  refine heq_of_eq ?_
  ext s
  exact eq_of_heq (h s s HEq.rfl)

/-- Natural transformations between equal functors are heterogeneously equal if their components
are. -/
private theorem natTrans_hext {X : Type*} [Category X] {Y : Type*} [Category Y]
    {P P' Q Q' : X ⥤ Y} (hP : P = P') (hQ : Q = Q') {α : P ⟶ Q} {α' : P' ⟶ Q'}
    (h : ∀ x, α.app x ≍ α'.app x) : α ≍ α' := by
  subst hP hQ
  exact heq_of_eq (NatTrans.ext (funext fun x => eq_of_heq (h x)))

/-- Profunctors are determined by their elements and actions. The actions are compared on
heterogeneously equal elements, as the types of elements of the two profunctors are only equal. -/
private theorem profunctor_ext {X Y : Type u} [Category.{u} X] [Category.{u} Y]
    {P Q : Profunctor.{u} X Y} (hobj : ∀ x y, (P.obj x).obj (op y) = (Q.obj x).obj (op y))
    (hlmap : ∀ (x : X) {y y' : Y} (k : y' ⟶ y) (s : (P.obj x).obj (op y))
      (s' : (Q.obj x).obj (op y)), s ≍ s' → (P.obj x).map k.op s ≍ (Q.obj x).map k.op s')
    (hrmap : ∀ {x x' : X} (k : x ⟶ x') (y : Y) (s : (P.obj x).obj (op y))
      (s' : (Q.obj x).obj (op y)), s ≍ s' → (P.map k).app (op y) s ≍ (Q.map k).app (op y) s') :
    P = Q := by
  have h : ∀ x, P.obj x = Q.obj x := fun x =>
    Functor.hext (fun y => hobj x y.unop) fun _ _ k =>
      typeHom_hext (hobj x _) (hobj x _) fun s s' => hlmap x k.unop s s'
  exact Functor.hext h fun x x' k => natTrans_hext (h x) (h x') fun y =>
    typeHom_hext (hobj x y.unop) (hobj x' y.unop) fun s s' => hrmap k y.unop s s'

end Straightening

open Straightening

/-- **Lax normal functors are determined by their elements**: the categories `F.obj a`, the
elements of the profunctors `prof F f` with their actions, and the composition constraints on
elements. The data are compared on heterogeneously equal arguments, as their types are only equal
once the categories `F.obj a` are. The 2-cells and units are determined by the structure: the
2-cells of `LocallyDiscrete Aᵒᵖ` are identities, and `F` is strictly unitary. -/
theorem LaxNormal.ext {A : Cat.{v₁, u₁}} {F G : LaxNormal A} (hobj : ∀ a, F.obj a = G.obj a)
    (helem : ∀ {c c' : A} (f : c ⟶ c') {x : F.obj ⟨op c⟩} {x' : G.obj ⟨op c⟩}
      {y : F.obj ⟨op c'⟩} {y' : G.obj ⟨op c'⟩}, x ≍ x' → y ≍ y' → Elem F f x y = Elem G f x' y')
    (hlmap : ∀ {c c' : A} (f : c ⟶ c') {x₁ x₂ : F.obj ⟨op c⟩} {x₁' x₂' : G.obj ⟨op c⟩}
      {y : F.obj ⟨op c'⟩} {y' : G.obj ⟨op c'⟩} (k : x₂ ⟶ x₁) (k' : x₂' ⟶ x₁') (s : Elem F f x₁ y)
      (s' : Elem G f x₁' y'), x₁ ≍ x₁' → x₂ ≍ x₂' → y ≍ y' → k ≍ k' → s ≍ s' →
        ((prof F f).obj y).map k.op s ≍ ((prof G f).obj y').map k'.op s')
    (hrmap : ∀ {c c' : A} (f : c ⟶ c') {x : F.obj ⟨op c⟩} {x' : G.obj ⟨op c⟩}
      {y₁ y₂ : F.obj ⟨op c'⟩} {y₁' y₂' : G.obj ⟨op c'⟩} (k : y₁ ⟶ y₂) (k' : y₁' ⟶ y₂')
      (s : Elem F f x y₁) (s' : Elem G f x' y₁'), x ≍ x' → y₁ ≍ y₁' → y₂ ≍ y₂' → k ≍ k' →
        s ≍ s' → ((prof F f).map k).app (op x) s ≍ ((prof G f).map k').app (op x') s')
    (hmul : ∀ {c c' c'' : A} (f : c ⟶ c') (g : c' ⟶ c'') {x : F.obj ⟨op c⟩} {x' : G.obj ⟨op c⟩}
      {y : F.obj ⟨op c'⟩} {y' : G.obj ⟨op c'⟩} {z : F.obj ⟨op c''⟩} {z' : G.obj ⟨op c''⟩}
      (s : Elem F f x y) (s' : Elem G f x' y') (t : Elem F g y z) (t' : Elem G g y' z'),
      x ≍ x' → y ≍ y' → z ≍ z' → s ≍ s' → t ≍ t' → mul s t ≍ mul s' t') :
    F = G := by
  obtain ⟨⟨⟨⟨⟨obj, map⟩, map₂⟩, map₂_id, _⟩, mapId, mapComp, _, _, _, _, _⟩, _, mapId_eq⟩ := F
  obtain ⟨⟨⟨⟨⟨obj', map'⟩, map₂'⟩, map₂_id', _⟩, mapId', mapComp', _, _, _, _, _⟩, _,
    mapId_eq'⟩ := G
  obtain rfl : obj = obj' := funext hobj
  obtain rfl : @map = @map' := by
    funext a b f
    exact profunctor_ext (fun _ _ => helem f.as.unop HEq.rfl HEq.rfl)
      (fun _ _ _ k s s' h => hlmap f.as.unop k k s s' HEq.rfl HEq.rfl HEq.rfl HEq.rfl h)
      (fun k _ s s' h => hrmap f.as.unop k k s s' HEq.rfl HEq.rfl HEq.rfl HEq.rfl h)
  obtain rfl : @map₂ = @map₂' := by
    funext a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    exact (map₂_id f).trans (map₂_id' f).symm
  obtain rfl : mapId = mapId' := funext fun a => (mapId_eq a).trans (mapId_eq' a).symm
  obtain rfl : @mapComp = @mapComp' := by
    funext a b c f g
    apply NatTrans.ext; funext x; apply NatTrans.ext; funext z; ext w
    induction w using Quot.ind with
    | mk w =>
      obtain ⟨y, t, s⟩ := w
      exact eq_of_heq (hmul g.as.unop f.as.unop s s t t HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl)
  rfl

/-! ## Morphisms with representable components -/

/-- A lax transformation from `F` to `G` restricted along `u`, with representable components, as
a map of elements. -/
structure ReprHom {A B : Cat.{v₁, u₁}} (u : A ⟶ B) (F : LaxNormal A) (G : LaxNormal B) where
  /-- The component functors `F.obj ⟨op a⟩ ⥤ G.obj ⟨op (u a)⟩`, on objects. -/
  obj : {a : A} → F.obj ⟨op a⟩ → G.obj ⟨op (u.toFunctor.obj a)⟩
  /-- The 2-cells, on elements. -/
  map : {a a' : A} → {f : a ⟶ a'} → {x : F.obj ⟨op a⟩} → {y : F.obj ⟨op a'⟩} →
    Elem F f x y → Elem G (u.toFunctor.map f) (obj x) (obj y)
  map_id : ∀ {a : A} (x : F.obj ⟨op a⟩), map (f := 𝟙 a) (𝟙 x) = 𝟙 (obj x) := by intros; rfl
  map_mul : ∀ {a a' a'' : A} {f : a ⟶ a'} {g : a' ⟶ a''} {x : F.obj ⟨op a⟩} {y : F.obj ⟨op a'⟩}
    {z : F.obj ⟨op a''⟩} (s : Elem F f x y) (t : Elem F g y z),
    map (mul s t) = mul (map s) (map t) := by intros; rfl

attribute [rewrite_rule] ReprHom.map_id ReprHom.map_mul

namespace ReprHom

variable {A B : Cat.{v₁, u₁}} {u : A ⟶ B} {F : LaxNormal A} {G : LaxNormal B}

/-- Transformations are determined by their actions on objects and elements. -/
theorem ext {φ ψ : ReprHom u F G} (hobj : ∀ (a : A) (x : F.obj ⟨op a⟩), φ.obj x = ψ.obj x)
    (hmap : ∀ (a a' : A) (f : a ⟶ a') (x : F.obj ⟨op a⟩) (y : F.obj ⟨op a'⟩) (s : Elem F f x y),
      HEq (φ.map s) (ψ.map s)) : φ = ψ := by
  obtain ⟨o, m, _, _⟩ := φ
  obtain ⟨o', m', _, _⟩ := ψ
  obtain rfl : @o = @o' := by funext a x; exact hobj a x
  obtain rfl : @m = @m' := by
    funext a a' f x y s; exact eq_of_heq (hmap a a' f x y s)
  rfl

/-- Transformations between equal lax normal functors are heterogeneously equal if they agree on
heterogeneously equal objects and elements. -/
theorem hext {F' : LaxNormal A} {G' : LaxNormal B} (hF : F = F') (hG : G = G') {φ : ReprHom u F G}
    {φ' : ReprHom u F' G'}
    (hobj : ∀ {a : A} (x : F.obj ⟨op a⟩) (x' : F'.obj ⟨op a⟩), x ≍ x' → φ.obj x ≍ φ'.obj x')
    (hmap : ∀ {a a' : A} {f : a ⟶ a'} {x : F.obj ⟨op a⟩} {y : F.obj ⟨op a'⟩}
      {x' : F'.obj ⟨op a⟩} {y' : F'.obj ⟨op a'⟩} (s : Elem F f x y) (s' : Elem F' f x' y'),
        x ≍ x' → y ≍ y' → s ≍ s' → φ.map s ≍ φ'.map s') :
    φ ≍ φ' := by
  subst hF hG
  exact heq_of_eq (ext (fun _ x => eq_of_heq (hobj x x HEq.rfl))
    (fun _ _ _ _ _ s => hmap s s HEq.rfl HEq.rfl HEq.rfl))

end ReprHom

/-- `IProf` (indexed profunctors), displayed over `Cat`: the lax normal functors from `Aᵒᵖ` into
profunctors over `A`, and the transformations with representable components over `u : A ⟶ B`. -/
def IProf : Displayed Cat.{v₁, u₁} where
  Ob := LaxNormal.{u}
  Hom := ReprHom
  id _ :=
    { obj := fun x => x
      map := fun s => s }
  comp φ ψ :=
    { obj := fun x => ψ.obj (φ.obj x)
      map := fun s => ψ.map (φ.map s) }

/-! ## Pullbacks and the fibration property -/

/-- The pullback `IProf.pullback u G` of a lax normal functor along `u : A ⟶ B`. -/
def IProf.pullback {A B : Cat.{v₁, u₁}} (u : A ⟶ B) (G : LaxNormal B) : LaxNormal A where
  obj a := G.obj ⟨op (u.toFunctor.obj a.as.unop)⟩
  map f := G.map (u.toFunctor.map f.as.unop).op.toLoc
  -- The 2-cell is built with the constructor of the hom-types of `LocallyDiscrete Bᵒᵖ`, rather
  -- than as an `eqToHom`, so that by eta it agrees with any 2-cell: `IProf.pullback (𝟙 A) G` is
  -- then `G` on the nose.
  map₂ η := G.map₂ ⟨by obtain rfl := LocallyDiscrete.eq_of_hom η; rfl⟩
  map₂_id _ := rfl
  map₂_comp η θ := G.map₂_comp _ _
  mapId _ := 𝟙 _
  mapComp f g :=
    G.mapComp (u.toFunctor.map f.as.unop).op.toLoc (u.toFunctor.map g.as.unop).op.toLoc
  mapComp_naturality_left η g := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    exact G.mapComp_naturality_left (𝟙 _) _
  mapComp_naturality_right f _ _ η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    exact G.mapComp_naturality_right _ (𝟙 _)
  map₂_associator f g h :=
    G.map₂_associator (u.toFunctor.map f.as.unop).op.toLoc (u.toFunctor.map g.as.unop).op.toLoc
      (u.toFunctor.map h.as.unop).op.toLoc
  map₂_leftUnitor f := G.map₂_leftUnitor (u.toFunctor.map f.as.unop).op.toLoc
  map₂_rightUnitor f := G.map₂_rightUnitor (u.toFunctor.map f.as.unop).op.toLoc
  map_id _ := rfl
  mapId_eq_eqToHom _ := rfl

/-- The cartesian lift of `G` along `u`: identities `IProf.pullback u G ⟶[u] G`. -/
def IProf.pullbackLift {A B : Cat.{v₁, u₁}} (u : A ⟶ B) (G : LaxNormal B) :
    IProf.Hom u (IProf.pullback u G) G where
  obj x := x
  map s := s

/-- The chosen lift is cartesian: a transformation over `v ≫ u` is its own factorization. -/
def IProf.isCartesianPullbackLift {A B : Cat.{v₁, u₁}} (u : A ⟶ B) (G : LaxNormal B) :
    IsCartesian (D := IProf) (IProf.pullbackLift u G) where
  lift _ _ χ := ⟨χ.obj, χ.map, χ.map_id, χ.map_mul⟩
  lift_fac _ _ _ := rfl
  lift_uniq _ hψ := by
    subst hψ
    rfl

/-- **`IProf` is a split fibration over `Cat`**, cloven by the pullbacks. Pullback along the
identity and along composites holds on the nose. -/
instance IProf.preSplitFib : PreSplitFib IProf.{u, v₁, u₁} where
  pull u G := IProf.pullback u G
  clift u G := IProf.pullbackLift u G
  isCartesianClift u G := IProf.isCartesianPullbackLift u G

/-- `IProf` is a split fibration: its chosen lifts, the pullbacks, are strictly functorial, by
`rfl`. -/
instance IProf.splitFib : SplitFib IProf.{u, v₁, u₁} := {}

end Displayed
