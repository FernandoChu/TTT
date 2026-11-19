import Displayed.Opfibration.OpcartesianFunctor
import TwoCategory.Limits.Comma

/-!
# The 2-category of split opfibrations over `A`

The split opfibrations over a category `A`, with the opcartesian functors over the identity of `A`
as 1-cells and the vertical natural transformations between them as 2-cells, form a 2-category
`SplitOpfibStr₂ A`, the 2-category in which the paper's remark on D2SFibs as fibrations is stated.
Its 1-category is the fibre over `A` of `SplitOpfibStr`. Its laws hold by `rfl`, and the components
of its operations are rules, as for `Arr B`.

A vertical natural transformation `η` between opcartesian functors commutes with the pushforwards:
`η (push α w) = pushMap α (η w)`, by the uniqueness of factorizations through the chosen lifts
(`VertNatTrans.app_push`). It is a rule, stated with `Opfib.push`, the unfolding of `D.push` that
appears in the laws of opcartesian functors, so that the comma objects below have their universal
property by `rfl`.

## Comma objects

The comma object of `f : X ⟶ Z` and `g : Y ⟶ Z` is computed fibrewise (`commaDisp f g`): its
objects over `a` are the triples `(x, y, θ : f x ⟶ g y)` of objects over `a` and a vertical
morphism (`CommaOb`), and its morphisms over `α` are the pairs of morphisms over `α` commuting with
them (`CommaHom`). It is a split opfibration, pushing the three components forward along `α`, the
third by `pushMap`. With its two projections and the 2-cell of the `θ`s, it is a comma object
(`commaIsComma`): the induced 1-cell of a cone `(l, r, τ)` sends `w` to `(l w, r w, τ w)`, an
opcartesian functor by the rule `app_push`, and the universal property holds by `rfl`. So
`SplitOpfibStr₂ A` has comma objects (`SplitOpfibStr₂.hasCommas`), and the comma AWFS and its dual
apply to it.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory

namespace Displayed

open scoped Displayed

/-- **The 2-category of split opfibrations over `A`**, on the split opfibrations with displayed
categories in `Displayed.{u, u} A`. As for `Displayed`, its own universe comes first:
`SplitOpfibStr₂.{u} A`. -/
structure SplitOpfibStr₂.{u', v, w} (A : Type w) [Category.{v} A] where
  /-- The displayed category. -/
  D : Displayed.{u', u'} A
  /-- Its split opcleavage. -/
  [str : SplitOpfib D]

attribute [instance] SplitOpfibStr₂.str

namespace SplitOpfibStr₂

variable {A : Type u₁} [Category.{v₁} A]

/-! ## Vertical natural transformations and pushforwards -/

/-- **A vertical natural transformation between opcartesian functors commutes with the
pushforwards**: its component at `push α w` is the transport of its component at `w`. -/
@[rewrite_rule]
theorem _root_.Displayed.VertNatTrans.app_push {D : Displayed.{u, u} A} {E : Displayed.{u, u} A}
    [SplitOpfib D] [SplitOpfib E] {F G : OpcartesianFunctor (𝟭 A) D E}
    (η : VertNatTrans F.toDispFunctor G.toDispFunctor) {a a' : A} (α : a ⟶ a') (w : D.Ob a) :
    η.app (Opfib.push α w) = E.pushMap α (η.app w) :=
  IsOpcartesian.hom_ext (E.isOpcartesianOlift α (F.toPre.obj w))
    ((η.naturality (D.olift α w)).trans (E.vert_olift α (η.app w)))

/-! ## The 2-category -/

/-- The 2-cells: the vertical natural transformations between the underlying displayed
functors. -/
instance homCategory (X Y : SplitOpfibStr₂.{u} A) :
    Category (OpcartesianFunctor (𝟭 A) X.D Y.D) where
  Hom H K := VertNatTrans H.toDispFunctor K.toDispFunctor
  id H := VertNatTrans.id H.toDispFunctor
  comp η θ := VertNatTrans.vcomp η θ
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance bicategory : Bicategory (SplitOpfibStr₂.{u} A) where
  Hom X Y := OpcartesianFunctor (𝟭 A) X.D Y.D
  id X := OpcartesianFunctor.id X.D
  comp H K := H.comp K
  homCategory := homCategory
  whiskerLeft H _ _ η :=
    { app x := η.app (H.toPre.obj x)
      naturality φ := η.naturality (H.toPre.map φ) }
  whiskerRight {_ _ _ H H'} η K :=
    { app x := K.toPre.map (η.app x)
      naturality φ := congrArg K.toPre.map (η.naturality φ) }
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange {_ _ _ _ _ _ _} η θ := VertNatTrans.ext' fun x => (θ.naturality (η.app x)).symm
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- **The split opfibrations over `A` form a 2-category.** -/
instance twoCategory : TwoCategory (SplitOpfibStr₂.{u} A) where
  toBicategory := bicategory
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl
  leftUnitor_eqToIso := by intros; rfl
  rightUnitor_eqToIso := by intros; rfl
  associator_eqToIso := by intros; rfl

/-! The components of the operations of `SplitOpfibStr₂ A` hold by `rfl`. They are rules, as the
matcher of rules does not unfold the instances to find them. -/

section

variable {X Y Z : SplitOpfibStr₂.{u} A}

@[rewrite_rule]
theorem id_obj {a : A} (x : X.D.Ob a) : (𝟙 X : X ⟶ X).toPre.obj x = x := rfl
@[rewrite_rule]
theorem id_map {a a' : A} {α : a ⟶ a'} {x : X.D.Ob a} {x' : X.D.Ob a'} (φ : x ⟶[α] x') :
    (𝟙 X : X ⟶ X).toPre.map φ = φ := rfl
@[rewrite_rule]
theorem comp_obj (H : X ⟶ Y) (K : Y ⟶ Z) {a : A} (x : X.D.Ob a) :
    (H ≫ K).toPre.obj x = K.toPre.obj (H.toPre.obj x) := rfl
@[rewrite_rule]
theorem comp_map (H : X ⟶ Y) (K : Y ⟶ Z) {a a' : A} {α : a ⟶ a'} {x : X.D.Ob a}
    {x' : X.D.Ob a'} (φ : x ⟶[α] x') :
    (H ≫ K).toPre.map φ = K.toPre.map (H.toPre.map φ) := rfl

variable {H H' H'' : X ⟶ Y}

@[rewrite_rule]
theorem id₂_app {a : A} (x : X.D.Ob a) : VertNatTrans.app (𝟙 H) x = 𝟙ᵈ (H.toPre.obj x) := rfl
@[rewrite_rule]
theorem comp₂_app (η : H ⟶ H') (θ : H' ⟶ H'') {a : A} (x : X.D.Ob a) :
    VertNatTrans.app (η ≫ θ) x = η.app x ≫ᵈ θ.app x := rfl
@[rewrite_rule]
theorem whiskerLeft_app (K : Z ⟶ X) (η : H ⟶ H') {a : A} (x : Z.D.Ob a) :
    VertNatTrans.app (K ◁ η) x = η.app (K.toPre.obj x) := rfl
@[rewrite_rule]
theorem whiskerRight_app (η : H ⟶ H') (K : Y ⟶ Z) {a : A} (x : X.D.Ob a) :
    VertNatTrans.app (η ▷ K) x = K.toPre.map (η.app x) := rfl

end

/-! ## Comma objects -/

section Comma

variable {X Y Z : SplitOpfibStr₂.{u} A} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- An object of the comma object over `a`: objects `x` and `y` over `a` and a vertical morphism
`f x ⟶ g y`. -/
structure CommaOb (a : A) where
  /-- The object of `X`. -/
  left : X.D.Ob a
  /-- The object of `Y`. -/
  right : Y.D.Ob a
  /-- The vertical morphism `f x ⟶ g y`. -/
  hom : f.toPre.obj left ⟶[𝟙 a] g.toPre.obj right

variable {f g}

/-- A morphism of the comma object over `α`: morphisms over `α` of `X` and `Y`, commuting with the
vertical morphisms. -/
@[ext]
structure CommaHom {a a' : A} (α : a ⟶ a') (c : CommaOb f g a) (c' : CommaOb f g a') where
  /-- The morphism of `X`. -/
  left : c.left ⟶[α] c'.left
  /-- The morphism of `Y`. -/
  right : c.right ⟶[α] c'.right
  w : f.toPre.map left ≫ᵈ c'.hom = c.hom ≫ᵈ g.toPre.map right

variable (f g)

/-- **The comma object of `f` and `g`**, as a displayed category: the triples `(x, y, θ)`, and the
pairs of morphisms commuting with them. -/
def commaDisp : Displayed.{u, u} A where
  Ob a := CommaOb f g a
  Hom α c c' := CommaHom α c c'
  id c := ⟨𝟙ᵈ c.left, 𝟙ᵈ c.right, rfl⟩
  comp {_ _ _ _ _ _ _ c''} φ ψ := ⟨φ.left ≫ᵈ ψ.left, φ.right ≫ᵈ ψ.right,
    (congrArg (f.toPre.map φ.left ≫ᵈ ·) ψ.w).trans
      (congrArg (· ≫ᵈ g.toPre.map ψ.right) φ.w)⟩

/-- The chosen lifts of the comma object: those of the components, the vertical morphism pushed
forward by `pushMap`. -/
@[instance_reducible]
def commaOpfib : Opfib (commaDisp f g) where
  push α c := ⟨X.D.push α c.left, Y.D.push α c.right, Z.D.pushMap α c.hom⟩
  olift α c := ⟨X.D.olift α c.left, Y.D.olift α c.right, rfl⟩
  isOpcartesianOlift α c :=
    { desc := fun α' _ χ =>
        ⟨(X.D.isOpcartesianOlift α c.left).desc α' χ.left,
          (Y.D.isOpcartesianOlift α c.right).desc α' χ.right,
          IsOpcartesian.hom_ext (Z.D.isOpcartesianOlift α (f.toPre.obj c.left))
            ((congrArg (fun t => f.toPre.map t ≫ᵈ _)
              ((X.D.isOpcartesianOlift α c.left).desc_fac α' χ.left)).trans
              (χ.w.trans (congrArg (fun t => c.hom ≫ᵈ g.toPre.map t)
                ((Y.D.isOpcartesianOlift α c.right).desc_fac α' χ.right).symm)))⟩
      desc_fac := fun α' _ χ => CommaHom.ext
        ((X.D.isOpcartesianOlift α c.left).desc_fac α' χ.left)
        ((Y.D.isOpcartesianOlift α c.right).desc_fac α' χ.right)
      desc_uniq := fun ψ h => CommaHom.ext
        ((X.D.isOpcartesianOlift α c.left).desc_uniq ψ.left (congrArg CommaHom.left h))
        ((Y.D.isOpcartesianOlift α c.right).desc_uniq ψ.right (congrArg CommaHom.right h)) }

/-- The comma object is a split opfibration. -/
instance commaSplitOpfib : SplitOpfib (commaDisp f g) :=
  @SplitOpfib.mk _ _ _ (@PreSplitOpfib.mk _ _ _ (commaOpfib f g) (fun _ => rfl)
    (fun _ _ _ => rfl)) (fun _ => rfl) (fun _ _ _ => rfl)

/-- The comma object, an object of `SplitOpfibStr₂ A`. -/
def commaObj : SplitOpfibStr₂.{u} A :=
  ⟨commaDisp f g⟩

/-- The first projection of the comma object. -/
def commaFst : commaObj f g ⟶ X where
  toPre :=
    { obj c := c.left
      map φ := φ.left }

/-- The second projection of the comma object. -/
def commaSnd : commaObj f g ⟶ Y where
  toPre :=
    { obj c := c.right
      map φ := φ.right }

/-- The 2-cell of the comma object, whose component at `(x, y, θ)` is `θ`. -/
def commaCell : commaFst f g ≫ f ⟶ commaSnd f g ≫ g where
  app c := c.hom
  naturality φ := φ.w

/-- The comma cone of `f` and `g`. -/
def commaCone : TwoCategory.CommaCone f g (commaObj f g) :=
  ⟨commaFst f g, commaSnd f g, commaCell f g⟩

variable {f g}

/-- The 1-cell into the comma object induced by a cone `(l, r, τ)`: `w ↦ (l w, r w, τ w)`. It
preserves the chosen lifts, the third component by the rule `app_push`. -/
def commaLift {W : SplitOpfibStr₂.{u} A} (t : TwoCategory.CommaCone f g W) :
    W ⟶ commaObj f g where
  toPre :=
    { obj w := ⟨t.left.toPre.obj w, t.right.toPre.obj w, t.hom.app w⟩
      map φ := ⟨t.left.toPre.map φ, t.right.toPre.map φ, t.hom.naturality φ⟩ }

/-- The 2-cell between 1-cells into the comma object induced by a morphism of cones. -/
def commaLift₂ {W : SplitOpfibStr₂.{u} A} {s t : W ⟶ commaObj f g}
    (φ : ((commaCone f g).precomposing W).obj s ⟶ ((commaCone f g).precomposing W).obj t) :
    s ⟶ t where
  app w := ⟨φ.left.app w, φ.right.app w, congrArg (fun θ => VertNatTrans.app θ w) φ.w⟩
  naturality ψ := CommaHom.ext (φ.left.naturality ψ) (φ.right.naturality ψ)

variable (f g)

/-- **The comma object of `f` and `g` is a comma object** of `SplitOpfibStr₂ A`, with the universal
property by `rfl`. -/
def commaIsComma : TwoCategory.IsComma (commaCone f g) where
  lift t := commaLift t
  fac _ := rfl
  uniq _ _ h := by cases h; rfl
  lift₂ φ := commaLift₂ φ
  fac₂ _ := rfl
  uniq₂ _ _ h := by cases h; rfl

/-- **`SplitOpfibStr₂ A` has comma objects**, computed fibrewise. -/
instance hasCommas : TwoCategory.HasCommas (SplitOpfibStr₂.{u} A) where
  comma f g := commaObj f g
  commaCone f g := commaCone f g
  isComma f g := commaIsComma f g

end Comma

end SplitOpfibStr₂

end Displayed
