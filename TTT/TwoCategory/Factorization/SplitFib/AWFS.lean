import TwoCategory.Factorization.SplitFib.Basic
import TwoCategory.Factorization.SplitOpfib.AWFS

/-!
# The dual comma factorization is an AWFS

The dual of `TwoCategory.Factorization.SplitOpfib.AWFS`. In a 2-category `B` with comma objects, the
factorization `f = L'f ≫ R'f` through `B/f` (`TwoCategory.Factorization.SplitFib.Basic`) is an AWFS
(`splitFibAWFS`): `R'` is a 2-monad and `L'` a 2-comonad on the arrow 2-category `Arr B`,
whose unit and counit are the squares of the factorization, and the square formed by the
comultiplication of `L'` and the multiplication of `R'` is a distributive law of `L'` over `R'`:

* the unit `f ⟶ R'f` is the square `(L'f, 𝟙)`, and the multiplication `R'(R'f) ⟶ R'f` is the
  square `(π'_f, 𝟙)`, where `π'_f : B/R'f ⟶ B/f` composes the universal 2-cells of `B/R'f` and
  `B/f`, in the order opposite to that of `π_f`;
* the counit `L'f ⟶ f` is the square `(𝟙, R'f)`, and the comultiplication `L'f ⟶ L'(L'f)` is the
  square `(𝟙, σ'_f)`, where `σ'_f : B/f ⟶ (B/f)/L'f` is induced by the 2-cell
  `τ'_f : 𝟙 ⟶ q'_f ≫ L'f`, itself induced by the 2-dimensional universal property of `B/f`;
* the distributive law `L'(R'f) ⟶ R'(L'f)` is the square `(σ'_f, π'_f)`.

These are the constructions of the comma AWFS of the 2-category with the 2-cells of `B` reversed,
whose comma object of `f` and `𝟙 B` is `B/f`: so the 2-cells `τ'_f` and the composites in `π'_f` go
the other way, and the equations are those of `SplitOpfib.AWFS` with their 2-cells reversed. As
there, they reduce by the universal property of comma objects (`comma_ext`, `comma_ext₂`) to
equations that hold by `rfl`, checked in the kernel.

The 2-categories of strict algebras of `R'` and coalgebras of `L'` are `SplitFib.RAlg B` and
`SplitFib.LCoalg B`.
-/

open CategoryTheory Bicategory

universe w v u

namespace CategoryTheory.TwoCategory.SplitFib

variable {B : Type u} [TwoCategory.{w, v} B] [HasCommas B]

open HasCommas

variable (f : Arr B)

/-! ## The 2-monad `R'` -/

/-- Composition in `B/f`: the 1-cell `π'_f : B/R'f ⟶ B/f` induced by the composite of the universal
2-cells of `B/R'f` and `B/f`. -/
def compMap : commaObj (R.obj f) ⟶ commaObj f :=
  (isComma (𝟙 f.cod) f.hom).lift
    ⟨(cone (R.obj f)).left, (cone (R.obj f)).right ≫ (cone f).right,
      (cone (R.obj f)).hom ≫ (cone (R.obj f)).right ◁ (cone f).hom⟩

/-! ## The 2-comonad `L'` -/

/-- The 2-cell `τ'_f : 𝟙 ⟶ q'_f ≫ L'f` of `B/f`, induced by the 2-dimensional universal property of
`B/f` from the universal 2-cell `ν'_f` and the identity of `q'_f`. -/
def counitCell : 𝟙 (commaObj f) ⟶ (cone f).right ≫ lMap f :=
  (isComma (𝟙 f.cod) f.hom).lift₂ (u := 𝟙 (commaObj f)) (v := (cone f).right ≫ lMap f)
    (CommaCone.homMk (cone f).hom (𝟙 (cone f).right) (by kernel_rfl))

/-- `L'f` whiskered with `τ'_f` is the identity. -/
@[rewrite_rule]
theorem lMap_whiskerLeft_counitCell : lMap f ◁ counitCell f = 𝟙 (lMap f) := by
  comma_ext₂ <;> kernel_rfl

/-- `L'f` whiskered with `τ'_f` is the identity, in the normal form of whiskerings. -/
@[rewrite_rule]
theorem lMap_whiskerLeft_counitCell_whiskerRight {z : B} (k : commaObj f ⟶ z) :
    lMap f ◁ counitCell f ▷ k = 𝟙 (lMap f ≫ k) := by
  kernel_exact congrArg (· ▷ k) (lMap_whiskerLeft_counitCell f)

/-- `L'f` is natural in squares: the equation of the square `L'.map m`, in the form in which it
appears in composites. -/
@[rewrite_rule]
theorem lMap_naturality {f g : Arr B} (m : f ⟶ g) : m.left ≫ lMap g = lMap f ≫ commaMap m := by
  comma_ext; kernel_rfl

@[rewrite_rule]
theorem lMap_naturality_assoc {f g : Arr B} (m : f ⟶ g) {z : B} (k : commaObj g ⟶ z) :
    m.left ≫ lMap g ≫ k = lMap f ≫ commaMap m ≫ k :=
  congrArg (· ≫ k) (lMap_naturality m)

@[rewrite_rule]
theorem lMap_naturality_whiskerLeft {f g : Arr B} (m : f ⟶ g) {z : B} {k k' : commaObj g ⟶ z}
    (η : k ⟶ k') : m.left ◁ lMap g ◁ η = lMap f ◁ commaMap m ◁ η :=
  eq_of_heq (whiskerLeft_congr (lMap_naturality m) η)

@[rewrite_rule]
theorem lMap_naturality_whiskerRight {f g : Arr B} (m : f ⟶ g) {z : B} {u u' : z ⟶ f.dom}
    (θ : u ⟶ u') : θ ▷ m.left ▷ lMap g = θ ▷ lMap f ▷ commaMap m :=
  eq_of_heq (whiskerRight_congr θ (lMap_naturality m))

/-- The naturality of `L'` at `R'.map m`, whose left side is `commaMap m`: the matcher does not see
it as the projection `(R'.map m).left`. -/
@[rewrite_rule]
theorem commaMap_comp_lMap {g : Arr B} (m : f ⟶ g) :
    commaMap m ≫ lMap (R.obj g) = lMap (R.obj f) ≫ commaMap (R.map m) :=
  lMap_naturality (R.map m)

@[rewrite_rule]
theorem commaMap_comp_lMap_assoc {g : Arr B} (m : f ⟶ g) {z : B}
    (k : commaObj (R.obj g) ⟶ z) :
    commaMap m ≫ lMap (R.obj g) ≫ k = lMap (R.obj f) ≫ commaMap (R.map m) ≫ k := by
  kernel_exact congrArg (· ≫ k) (commaMap_comp_lMap f m)

/-- `τ'` is natural in squares. -/
@[rewrite_rule]
theorem commaMap_whiskerLeft_counitCell {f g : Arr B} (m : f ⟶ g) :
    commaMap m ◁ counitCell g = counitCell f ▷ commaMap m := by
  comma_ext₂ <;> kernel_rfl

/-- The 1-cell `σ'_f : B/f ⟶ (B/f)/L'f` induced by `τ'_f`. -/
def coassocMap : commaObj f ⟶ commaObj (L.obj f) :=
  (isComma (𝟙 (commaObj f)) (lMap f)).lift
    ⟨𝟙 (commaObj f), (cone f).right, counitCell f⟩

/-- The comultiplication `L'f ⟶ L'(L'f)`, the square `(𝟙, σ'_f)`. -/
def coassocHom : L.obj f ⟶ L.obj (L.obj f) :=
  ⟨𝟙 f.dom, coassocMap f, (isComma _ _).ext (by kernel_rfl)⟩

/-! ### Naturality

The 1-dimensional naturality of `π'` and `σ'` is a rule, so that their 2-dimensional naturality is
stated without transport. -/

variable {f} {g : Arr B} {m n : f ⟶ g}

@[rewrite_rule]
theorem compMap_naturality (m : f ⟶ g) :
    compMap f ≫ commaMap m = commaMap (R.map m) ≫ compMap g := by
  comma_ext; kernel_rfl

@[rewrite_rule]
theorem coassocMap_naturality (m : f ⟶ g) :
    commaMap m ≫ coassocMap g = coassocMap f ≫ commaMap (L.map m) := by
  comma_ext; kernel_rfl

theorem lMap_naturality₂ (α : m ⟶ n) : lMap f ◁ commaMap₂ α = α.left ▷ lMap g := by
  comma_ext₂ <;> kernel_rfl

theorem compMap_naturality₂ (α : m ⟶ n) :
    compMap f ◁ commaMap₂ α = commaMap₂ (R.map₂ α) ▷ compMap g := by
  comma_ext₂ <;> kernel_rfl

theorem coassocMap_naturality₂ (α : m ⟶ n) :
    commaMap₂ α ▷ coassocMap g = coassocMap f ◁ commaMap₂ (L.map₂ α) := by
  comma_ext₂ <;> kernel_rfl

variable (f)

/-- The equation of the comultiplication square, `L'(L'f) = L'f ≫ σ'_f`. -/
@[rewrite_rule]
theorem lMap_L_obj : lMap (L.obj f) = lMap f ≫ coassocMap f := by
  comma_ext; kernel_rfl

/-- `τ'_{L'f}` and `τ'_f` agree along `σ'_f`. -/
@[rewrite_rule]
theorem coassocMap_whiskerLeft_counitCell :
    coassocMap f ◁ counitCell (L.obj f) = counitCell f ▷ coassocMap f := by
  comma_ext₂ <;> kernel_rfl

theorem coassocMap_coassoc :
    coassocMap f ≫ coassocMap (L.obj f) = coassocMap f ≫ commaMap (coassocHom f) := by
  comma_ext; kernel_rfl

/-! ## The 2-monad `R'` and the 2-comonad `L'`

As in `SplitOpfib.AWFS`, their 1-dimensional data are separate definitions. -/

/-- The 1-dimensional data of the 2-monad `R'`. -/
def rPreMonad : PreTwoMonad (Arr B) where
  T := R
  η f := ⟨lMap f, 𝟙 f.cod, by kernel_rfl⟩
  μ f := ⟨compMap f, 𝟙 f.cod, by kernel_rfl⟩
  η_naturality := by arr_ext
  μ_naturality := by arr_ext
  unit_left := by arr_ext
  unit_right := by arr_ext
  assoc := by arr_ext

/-- `R'` is a 2-monad on the arrow 2-category. -/
def rMonad : TwoMonad (Arr B) where
  toPreTwoMonad := rPreMonad
  η_naturality₂ α := Arr.Hom₂.ext (lMap_naturality₂ α) (by kernel_rfl)
  μ_naturality₂ α := Arr.Hom₂.ext (compMap_naturality₂ α) (by kernel_rfl)

/-- The 1-dimensional data of the 2-comonad `L'`. -/
def lPreComonad : PreTwoComonad (Arr B) where
  T := L
  ε f := ⟨𝟙 f.dom, (cone f).left, by kernel_rfl⟩
  δ f := coassocHom f
  ε_naturality := by arr_ext
  δ_naturality := by arr_ext
  counit_left := by arr_ext
  counit_right := by arr_ext
  coassoc f := Arr.Hom.ext rfl (coassocMap_coassoc f)

/-- `L'` is a 2-comonad on the arrow 2-category. -/
def lComonad : TwoComonad (Arr B) where
  toPreTwoComonad := lPreComonad
  ε_naturality₂ := by arr_ext
  δ_naturality₂ α := Arr.Hom₂.ext (by kernel_rfl) (coassocMap_naturality₂ α)

variable (B)

/-- The 2-category of strict algebras of the 2-monad `R'`. -/
abbrev RAlg :=
  (rMonad (B := B)).Alg

/-- The 2-category of strict coalgebras of the 2-comonad `L'`. -/
abbrev LCoalg :=
  (lComonad (B := B)).Coalg

variable {B}

/-! ## The distributive law -/

/-- `L'(R'f)` is a section of the composition `π'_f`: the left unit law of `R'`. It is a rule, so
the square `(σ'_f, π'_f)` commutes by `rfl`. -/
@[rewrite_rule]
theorem lMap_comp_compMap : lMap (R.obj f) ≫ compMap f = 𝟙 (commaObj f) := by
  comma_ext; kernel_rfl

@[rewrite_rule]
theorem lMap_comp_compMap_assoc {z : B} (k : commaObj f ⟶ z) :
    lMap (R.obj f) ≫ compMap f ≫ k = k :=
  congrArg (· ≫ k) (lMap_comp_compMap f)

/-- The component `L'(R'f) ⟶ R'(L'f)` of the distributive law, the square `(σ'_f, π'_f)`. -/
def distribHom : L.obj (R.obj f) ⟶ R.obj (L.obj f) :=
  ⟨coassocMap f, compMap f, by kernel_rfl⟩

/-- `π'_f` whiskered with `τ'_f`, by the 2-dimensional universal property of `B/f`. -/
@[rewrite_rule]
theorem compMap_whiskerLeft_counitCell :
    compMap f ◁ counitCell f =
      counitCell (R.obj f) ▷ compMap f ≫ (cone (R.obj f)).right ◁ counitCell f := by
  comma_ext₂
  · erw [comp_whiskerRight]
    kernel_rfl
  · erw [comp_whiskerRight]
    exact Eq.trans (b := 𝟙 _) (by kernel_rfl) ((Category.id_comp _).symm.trans (by kernel_rfl))

/-- The equation of the distributive law that is not a (co)monad law,
`π'_f ≫ σ'_f = σ'_{R'f} ≫ commaMap (σ'_f, π'_f) ≫ π'_{L'f}`. -/
theorem compMap_coassocMap :
    compMap f ≫ coassocMap f =
      coassocMap (R.obj f) ≫ commaMap (distribHom f) ≫ compMap (L.obj f) := by
  comma_ext; kernel_rfl

/-- The 1-dimensional data of the distributive law of `L'` over `R'`. -/
def preDistributiveLaw : PreDistributiveLaw (lPreComonad (B := B)) rPreMonad where
  app f := distribHom f
  naturality := by arr_ext
  unit := by arr_ext
  mult f := by
    apply Arr.Hom.ext
    · kernel_exact compMap_coassocMap f
    · comma_ext; kernel_rfl
  counit := by arr_ext
  comult f := by
    apply Arr.Hom.ext
    · comma_ext; kernel_rfl
    · kernel_exact compMap_coassocMap f

/-- The distributive law of the 2-comonad `L'` over the 2-monad `R'`. -/
def distributiveLaw : DistributiveLaw (lComonad (B := B)) rMonad where
  toPreDistributiveLaw := preDistributiveLaw
  naturality₂ α := Arr.Hom₂.ext (coassocMap_naturality₂ α) (compMap_naturality₂ α).symm

end CategoryTheory.TwoCategory.SplitFib

/-! ## The AWFS -/

namespace CategoryTheory.TwoCategory

variable (B : Type u) [TwoCategory.{w, v} B] [HasCommas B]

/-- The 2-comonad `L'` and the 2-monad `R'`, as the data of an AWFS. -/
def splitFibAWFSData : AWFSData B where
  L := SplitFib.lComonad
  R := SplitFib.rMonad
  L_obj_dom _ := rfl
  R_obj_cod _ := rfl
  L_obj_cod _ := rfl

/-- The 1-dimensional part of the AWFS of the dual comma factorization. -/
def splitFibPreAWFS : PreAWFS B where
  toAWFSData := splitFibAWFSData B
  fac _ := rfl
  L_map_left _ := rfl
  R_map_right _ := rfl
  L_map_right _ := rfl
  ε_left _ := rfl
  ε_right _ := rfl
  η_left _ := rfl
  η_right _ := rfl
  dist := SplitFib.distributiveLaw
  dist_left _ := rfl
  dist_right _ := rfl

/-- **The AWFS of split fibrations**: the dual comma factorization is an AWFS. -/
def splitFibAWFS : AWFS B where
  toPreAWFS := splitFibPreAWFS B
  L_map₂_left _ := rfl
  R_map₂_right _ := rfl
  L_map₂_right _ := rfl

end CategoryTheory.TwoCategory
