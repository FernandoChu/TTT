import DoubleDisplayed.D2SFib.Straightening.Unstraighten

/-!
# Street's two-sided fibrations are the D2SFibs over constant families

The paper's remark on Street's two-sided fibrations. A span `A ← E → B` is a category `E` displayed
over the product `A × B`. In the paper's variance, covariant in `A` and contravariant in `B`, it is
a split two-sided fibration in Street's sense (`SplitTwoSidedFib E`) when:

* every `α : a ⟶ a'` has a chosen lift `pushLift α e : e ⟶[(α, 𝟙 b)] push α e`, opcartesian for
  the projection to `A` (`IsOpcartesianFst`): every morphism out of `e` over `(α ≫ α', g)`, for any
  `g`, factors uniquely through it over `(α', g)`;
* every `β : b ⟶ b'` has a chosen lift `pullLift β e : pull β e ⟶[(𝟙 a, β)] e`, cartesian for the
  projection to `B` (`IsCartesianSnd`): every morphism into `e` over `(f, g ≫ β)`, for any `f`,
  factors uniquely through it over `(f, g)`;
* the chosen lifts are split, and interchange strictly: `push α (pull β e) = pull β (push α e)`,
  with `pullLift β e ≫ pushLift α e = pushLift α (pull β e) ≫ pullLift β (push α e)`.

As for D2SFibs (`D2SFib/Basic`), the cloven structure (`TwoSidedFib`), the equations of objects
(`PreSplitTwoSidedFib`, which are rewrite rules) and those of lifts (`SplitTwoSidedFib`) are three
classes.

The constant functor `constCat A B : A ⥤ Cat` at `B` has unstraightening `∫ (constCat A B)`, whose
total category is `A ⋉ const_B ≅ A × B`: its objects over `a` are those of `B`, and its morphisms
over `f` from `b` to `b'` the morphisms `b ⟶ b'`. So `E` is a category doubly displayed over it
(`ofProd E`), with the same objects and morphisms, and conversely (`toProd`). **`E` is a split
two-sided fibration if and only if `ofProd E` is a split D2SFib** (`splitD2SFibEquiv`). The chosen
lifts are the same, and so are the opcartesian properties: those of D2SFibs are over the chosen
lifts `(α, 𝟙)` of `∫ (constCat A B)`. The cartesian ones differ: those of D2SFibs are among the
morphisms over `𝟙 a` only, those of Street among all morphisms. The second give the first by
restriction (`IsCartesianSnd.toIsCartesian`), and the first give the second, by factoring a
morphism over `(f, g ≫ β)` through the opcartesian lift of `f` first (`isCartesianSnd_pullLift`).

The dependent profunctors over `constCat A B` are the profunctors from `A` to `B`: the index
category `(∫ (constCat A B ⋙ opFunctor')).Total` is isomorphic to `A × Bᵒᵖ` (`prodOpIso`). So the
unstraightening of a profunctor `P : A × Bᵒᵖ ⥤ Cat`, as a dependent profunctor, is a split
two-sided fibration (`twoSidedUnstraightening`, Street's two-sided Grothendieck construction).
Street's equivalence between profunctors and split two-sided fibrations, with the categories of
both, is in `D2SFib/TwoSidedEquiv`.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory Displayed

open scoped Displayed DoubleDisplayed Displayed.Opfibration.Straightening

namespace DoubleDisplayed

variable (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B]

/-- The constant functor at `B`, whose unstraightening has total category `A ⋉ const_B ≅ A × B`.
Its dependent profunctors are the profunctors from `A` to `B`. -/
abbrev constCat : A ⥤ Cat.{v₂, u₂} :=
  (Functor.const A).obj (Cat.of B)

variable {A B}

/-! ## Street's two-sided fibrations -/

/-- The morphism `(f, g) : (a, b) ⟶ (a', b')` of `A × B`. -/
abbrev pairHom {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b') : ((a, b) : A × B) ⟶ (a', b') :=
  (f, g)

section Cartesian

variable {E : Displayed.{v₃, u₃} (A × B)}

/-- `φ : e ⟶[(α, 𝟙 b)] e'` is *opcartesian for the projection to `A`*: every morphism out of `e`
over `(α ≫ α', g)` factors uniquely through `φ` over `(α', g)`. The factorization is data. -/
structure IsOpcartesianFst {a a' : A} {α : a ⟶ a'} {b : B} {e : E.Ob (a, b)} {e' : E.Ob (a', b)}
    (φ : e ⟶[pairHom α (𝟙 b)] e') where
  /-- The factorization of `χ` through `φ`. -/
  desc : ∀ {a'' : A} (α' : a' ⟶ a'') {b'' : B} (g : b ⟶ b'') {e'' : E.Ob (a'', b'')},
    (e ⟶[pairHom (α ≫ α') g] e'') → (e' ⟶[pairHom α' g] e'')
  desc_fac : ∀ {a'' : A} (α' : a' ⟶ a'') {b'' : B} (g : b ⟶ b'') {e'' : E.Ob (a'', b'')}
    (χ : e ⟶[pairHom (α ≫ α') g] e''), φ ≫ᵈ desc α' g χ = χ
  /-- Any factorization of `χ` through `φ` agrees with `desc`. -/
  desc_uniq : ∀ {a'' : A} {α' : a' ⟶ a''} {b'' : B} {g : b ⟶ b''} {e'' : E.Ob (a'', b'')}
    {χ : e ⟶[pairHom (α ≫ α') g] e''}
    (ψ : e' ⟶[pairHom α' g] e''), φ ≫ᵈ ψ = χ → ψ = desc α' g χ

/-- `φ : e' ⟶[(𝟙 a, β)] e` is *cartesian for the projection to `B`*: every morphism into `e` over
`(f, g ≫ β)` factors uniquely through `φ` over `(f, g)`. The factorization is data. -/
structure IsCartesianSnd {a : A} {b b' : B} {β : b ⟶ b'} {e' : E.Ob (a, b)} {e : E.Ob (a, b')}
    (φ : e' ⟶[pairHom (𝟙 a) β] e) where
  /-- The factorization of `χ` through `φ`. -/
  lift : ∀ {a₀ : A} (f : a₀ ⟶ a) {b₀ : B} (g : b₀ ⟶ b) {e₀ : E.Ob (a₀, b₀)},
    (e₀ ⟶[pairHom f (g ≫ β)] e) → (e₀ ⟶[pairHom f g] e')
  lift_fac : ∀ {a₀ : A} (f : a₀ ⟶ a) {b₀ : B} (g : b₀ ⟶ b) {e₀ : E.Ob (a₀, b₀)}
    (χ : e₀ ⟶[pairHom f (g ≫ β)] e), lift f g χ ≫ᵈ φ = χ
  /-- Any factorization of `χ` through `φ` agrees with `lift`. -/
  lift_uniq : ∀ {a₀ : A} {f : a₀ ⟶ a} {b₀ : B} {g : b₀ ⟶ b} {e₀ : E.Ob (a₀, b₀)}
    {χ : e₀ ⟶[pairHom f (g ≫ β)] e}
    (ψ : e₀ ⟶[pairHom f g] e'), ψ ≫ᵈ φ = χ → ψ = lift f g χ

instance {a a' : A} {α : a ⟶ a'} {b : B} {e : E.Ob (a, b)} {e' : E.Ob (a', b)}
    (φ : e ⟶[pairHom α (𝟙 b)] e') : Subsingleton (IsOpcartesianFst φ) where
  allEq H H' := by
    obtain ⟨d, fac, _⟩ := H
    obtain ⟨d', _, uniq'⟩ := H'
    obtain rfl : @d = @d' := by
      funext a'' α' b'' g e'' χ
      exact uniq' _ (fac α' g χ)
    rfl

instance {a : A} {b b' : B} {β : b ⟶ b'} {e' : E.Ob (a, b)} {e : E.Ob (a, b')}
    (φ : e' ⟶[pairHom (𝟙 a) β] e) : Subsingleton (IsCartesianSnd φ) where
  allEq H H' := by
    obtain ⟨l, fac, _⟩ := H
    obtain ⟨l', _, uniq'⟩ := H'
    obtain rfl : @l = @l' := by
      funext a₀ f b₀ g e₀ χ
      exact uniq' _ (fac f g χ)
    rfl

end Cartesian

/-- **A two-sided fibration** (cloven), in Street's sense, from `A` to `B`, covariant in `A` and
contravariant in `B`: chosen lifts of the morphisms of `A`, vertical over `B` and opcartesian for
the projection to `A`, and chosen lifts of the morphisms of `B`, vertical over `A` and cartesian for
the projection to `B`. -/
class TwoSidedFib (E : Displayed.{v₃, u₃} (A × B)) where
  /-- The chosen pushforward along `α`. -/
  push : {a a' : A} → (α : a ⟶ a') → {b : B} → E.Ob (a, b) → E.Ob (a', b)
  /-- The chosen lift of `α`, over `(α, 𝟙 b)`. -/
  pushLift : ∀ {a a' : A} (α : a ⟶ a') {b : B} (e : E.Ob (a, b)),
    e ⟶[pairHom α (𝟙 b)] push α e
  isOpcartesianPushLift : ∀ {a a' : A} (α : a ⟶ a') {b : B} (e : E.Ob (a, b)),
    IsOpcartesianFst (pushLift α e)
  /-- The chosen pullback along `β`. -/
  pull : {a : A} → {b b' : B} → (β : b ⟶ b') → E.Ob (a, b') → E.Ob (a, b)
  /-- The chosen lift of `β`, over `(𝟙 a, β)`. -/
  pullLift : ∀ {a : A} {b b' : B} (β : b ⟶ b') (e : E.Ob (a, b')),
    pull β e ⟶[pairHom (𝟙 a) β] e
  isCartesianPullLift : ∀ {a : A} {b b' : B} (β : b ⟶ b') (e : E.Ob (a, b')),
    IsCartesianSnd (pullLift β e)

/-- A pre-split two-sided fibration: the chosen pushforwards and pullbacks are strictly
functorial and interchange. These axioms are rewrite rules. -/
class PreSplitTwoSidedFib (E : Displayed.{v₃, u₃} (A × B)) extends TwoSidedFib E where
  push_id : ∀ {a : A} {b : B} (e : E.Ob (a, b)), push (𝟙 a) e = e := by intros; rfl
  push_comp : ∀ {a a' a'' : A} (α : a ⟶ a') (α' : a' ⟶ a'') {b : B} (e : E.Ob (a, b)),
    push (α ≫ α') e = push α' (push α e) := by intros; rfl
  pull_id : ∀ {a : A} {b : B} (e : E.Ob (a, b)), pull (𝟙 b) e = e := by intros; rfl
  pull_comp : ∀ {a : A} {b b' b'' : B} (β : b ⟶ b') (β' : b' ⟶ b'') (e : E.Ob (a, b'')),
    pull (β ≫ β') e = pull β (pull β' e) := by intros; rfl
  push_pull : ∀ {a a' : A} (α : a ⟶ a') {b b' : B} (β : b ⟶ b') (e : E.Ob (a, b')),
    push α (pull β e) = pull β (push α e) := by intros; rfl

attribute [rewrite_rule] PreSplitTwoSidedFib.push_id PreSplitTwoSidedFib.push_comp
  PreSplitTwoSidedFib.pull_id PreSplitTwoSidedFib.pull_comp PreSplitTwoSidedFib.push_pull

/-- **A split two-sided fibration**, in Street's sense: a pre-split two-sided fibration whose
chosen lifts are strictly functorial and interchange. As for `SplitD2SFib`, the pre-split structure
is an instance field, so that its rules type the axioms on lifts. -/
class SplitTwoSidedFib (E : Displayed.{v₃, u₃} (A × B)) where
  /-- The underlying pre-split two-sided fibration. -/
  [toPreSplitTwoSidedFib : PreSplitTwoSidedFib E]
  pushLift_id : ∀ {a : A} {b : B} (e : E.Ob (a, b)), TwoSidedFib.pushLift (𝟙 a) e = 𝟙ᵈ e := by
    intros; rfl
  pushLift_comp : ∀ {a a' a'' : A} (α : a ⟶ a') (α' : a' ⟶ a'') {b : B} (e : E.Ob (a, b)),
    TwoSidedFib.pushLift (α ≫ α') e =
      TwoSidedFib.pushLift α e ≫ᵈ TwoSidedFib.pushLift α' (TwoSidedFib.push α e) := by
    intros; rfl
  pullLift_id : ∀ {a : A} {b : B} (e : E.Ob (a, b)), TwoSidedFib.pullLift (𝟙 b) e = 𝟙ᵈ e := by
    intros; rfl
  pullLift_comp : ∀ {a : A} {b b' b'' : B} (β : b ⟶ b') (β' : b' ⟶ b'') (e : E.Ob (a, b'')),
    TwoSidedFib.pullLift (β ≫ β') e =
      TwoSidedFib.pullLift β (TwoSidedFib.pull β' e) ≫ᵈ TwoSidedFib.pullLift β' e := by
    intros; rfl
  pushLift_pullLift : ∀ {a a' : A} (α : a ⟶ a') {b b' : B} (β : b ⟶ b') (e : E.Ob (a, b')),
    TwoSidedFib.pullLift β e ≫ᵈ TwoSidedFib.pushLift α e =
      TwoSidedFib.pushLift α (TwoSidedFib.pull β e) ≫ᵈ
        TwoSidedFib.pullLift β (TwoSidedFib.push α e) := by
    intros; rfl

attribute [instance_reducible, instance] SplitTwoSidedFib.toPreSplitTwoSidedFib

/-! ## Categories over `A × B` as categories doubly displayed over `∫ (constCat A B)` -/

/-- **A category displayed over `A × B` as a category doubly displayed over `∫ (constCat A B)`**,
with the same objects and morphisms: a morphism of `∫ (constCat A B)` over `f` is a morphism of
`B`. -/
def ofProd (E : Displayed.{v₃, u₃} (A × B)) : DoubleDisplayed.{v₃, u₃} (∫ (constCat A B)) where
  Ob {a} b := E.Ob ((a, b) : A × B)
  Hom {a a' f b b'} g e e' :=
    E.Hom (pairHom f (g : b ⟶ b')) e e'
  id e := 𝟙ᵈ e
  comp θ θ' := θ ≫ᵈ θ'

/-- **A category doubly displayed over `∫ (constCat A B)` as a category displayed over `A × B`**,
with the same objects and morphisms, inverse to `ofProd` (`ofProd_toProd`, `toProd_ofProd`). -/
def toProd (C : DoubleDisplayed.{v₃, u₃} (∫ (constCat A B))) : Displayed.{v₃, u₃} (A × B) where
  Ob x := C.Ob (a := x.1) x.2
  Hom {x y} h e e' := C.Hom (f := h.1) (b := x.2) (b' := y.2) h.2 e e'
  id e := 𝟙ᵈᵈ e
  comp θ θ' := θ ≫ᵈᵈ θ'

theorem ofProd_toProd (C : DoubleDisplayed.{v₃, u₃} (∫ (constCat A B))) : ofProd (toProd C) = C :=
  rfl

theorem toProd_ofProd (E : Displayed.{v₃, u₃} (A × B)) : toProd (ofProd E) = E :=
  rfl

/-! The rules of D2SFibs over `∫ (constCat A B)` are stated with its identities and composites,
which unfold to those of `B` only through `Cat.of B`, so they do not fire on the identities and
composites of `B`, with which two-sided fibrations are stated. These are their forms with those of
`B`, as rules. -/

section Rules

variable {E : Displayed.{v₃, u₃} (A × B)}

/-- The identity of `B`, as a vertical morphism of `∫ (constCat A B)`. -/
theorem id_eq_constCat_id {a : A} (b : B) :
    @Eq ((∫ (constCat A B)).Hom (𝟙 a) b b) (𝟙 b : b ⟶ b) ((∫ (constCat A B)).id b) :=
  rfl

/-- A composite of `B`, as a composite of vertical morphisms of `∫ (constCat A B)`. -/
theorem comp_eq_constCat_comp {a : A} {b b' b'' : B} (β : b ⟶ b') (β' : b' ⟶ b'') :
    @Eq ((∫ (constCat A B)).Hom (𝟙 a) b b'') (β ≫ β' : b ⟶ b'')
      ((∫ (constCat A B)).comp (f := 𝟙 a) (g := 𝟙 a) β β') :=
  rfl

@[rewrite_rule]
theorem ofProd_pull_id [PreSplitD2SFib (ofProd E)] {a : A} {b : B} (e : E.Ob (a, b)) :
    D2SFib.pull (C := ofProd E) (𝟙 b : b ⟶ b) e = e :=
  (congrArg (fun β => D2SFib.pull (C := ofProd E) β e) (id_eq_constCat_id b)).trans
    (PreSplitD2SFib.pull_id (C := ofProd E) e)

@[rewrite_rule]
theorem ofProd_pull_comp [PreSplitD2SFib (ofProd E)] {a : A} {b b' b'' : B} (β : b ⟶ b')
    (β' : b' ⟶ b'') (e : E.Ob (a, b'')) :
    D2SFib.pull (C := ofProd E) (β ≫ β' : b ⟶ b'') e =
      D2SFib.pull (C := ofProd E) (β : b ⟶ b')
        (D2SFib.pull (C := ofProd E) (β' : b' ⟶ b'') e) :=
  (congrArg (fun γ => D2SFib.pull (C := ofProd E) γ e) (comp_eq_constCat_comp β β')).trans
    (PreSplitD2SFib.pull_comp (C := ofProd E) β β' e)

@[rewrite_rule]
theorem ofProd_pullLift_id [SplitD2SFib (ofProd E)] {a : A} {b : B} (e : E.Ob (a, b)) :
    D2SFib.pullLift (C := ofProd E) (𝟙 b : b ⟶ b) e = (ofProd E).id e :=
  eq_of_heq ((congr_arg_heq (fun β => D2SFib.pullLift (C := ofProd E) β e)
    (id_eq_constCat_id b)).trans (heq_of_eq (SplitD2SFib.pullLift_id (C := ofProd E) e)))

@[rewrite_rule]
theorem ofProd_pullLift_comp [SplitD2SFib (ofProd E)] {a : A} {b b' b'' : B} (β : b ⟶ b')
    (β' : b' ⟶ b'') (e : E.Ob (a, b'')) :
    D2SFib.pullLift (C := ofProd E) (β ≫ β' : b ⟶ b'') e =
      D2SFib.pullLift (C := ofProd E) (β : b ⟶ b')
          (D2SFib.pull (C := ofProd E) (β' : b' ⟶ b'') e) ≫ᵈᵈ
        D2SFib.pullLift (C := ofProd E) (β' : b' ⟶ b'') e :=
  eq_of_heq ((congr_arg_heq (fun γ => D2SFib.pullLift (C := ofProd E) γ e)
    (comp_eq_constCat_comp β β')).trans
      (heq_of_eq (SplitD2SFib.pullLift_comp (C := ofProd E) β β' e)))

end Rules

/-! ## From two-sided fibrations to D2SFibs -/

section ToD2SFib

variable {E : Displayed.{v₃, u₃} (A × B)}

/-- A morphism cartesian for the projection to `B` is cartesian among the vertical morphisms of
`ofProd E`. -/
def IsCartesianSnd.toIsCartesian {a : A} {b b' : B} {β : b ⟶ b'} {e' : E.Ob (a, b)}
    {e : E.Ob (a, b')} {φ : e' ⟶[pairHom (𝟙 a) β] e} (H : IsCartesianSnd φ) :
    DoubleDisplayed.IsCartesian (C := ofProd E) (a := a) (b := b) (b' := b') (g := β) (s := e')
      (t := e) φ where
  lift {_} g₀ {_} χ := H.lift (𝟙 a) g₀ χ
  lift_fac {_} g₀ {_} χ := H.lift_fac (𝟙 a) g₀ χ
  lift_uniq ψ h := H.lift_uniq ψ h

/-- A morphism opcartesian for the projection to `A` is opcartesian in `ofProd E`, over the chosen
lift of `∫ (constCat A B)`. -/
def IsOpcartesianFst.toIsOpcartesian {a a' : A} {α : a ⟶ a'} {b : B} {e : E.Ob (a, b)}
    {e' : E.Ob (a', b)} {φ : e ⟶[pairHom α (𝟙 b)] e'} (H : IsOpcartesianFst φ) :
    DoubleDisplayed.IsOpcartesian (C := ofProd E) (a := a) (a' := a') (f := α) (b := b) (b' := b)
      (g := (∫ (constCat A B)).olift α b) (c := e) (c' := e') φ where
  desc {_ f' _} g' {_} χ := H.desc f' g' χ
  desc_fac {_ f' _} g' {_} χ := H.desc_fac f' g' χ
  desc_uniq ψ h := H.desc_uniq ψ h

variable [s : SplitTwoSidedFib E]

/-- The D2SFib of a two-sided fibration: the same chosen lifts. -/
@[instance_reducible]
def d2sFibOfTwoSided : D2SFib (ofProd E) where
  pull β e := TwoSidedFib.pull (E := E) β e
  pullLift β e := TwoSidedFib.pullLift (E := E) β e
  isCartesianPullLift β e := (TwoSidedFib.isCartesianPullLift (E := E) β e).toIsCartesian
  push α _ e := TwoSidedFib.push (E := E) α e
  pushLift α _ e := TwoSidedFib.pushLift (E := E) α e
  isOpcartesianPushLift α _ e := (TwoSidedFib.isOpcartesianPushLift (E := E) α e).toIsOpcartesian

/-- The pre-split D2SFib of a split two-sided fibration. -/
@[instance_reducible]
def preSplitD2SFibOfTwoSided : PreSplitD2SFib (ofProd E) :=
  @PreSplitD2SFib.mk _ _ _ _ _ d2sFibOfTwoSided
    (fun e => PreSplitTwoSidedFib.pull_id (E := E) e)
    (fun β β' e => PreSplitTwoSidedFib.pull_comp (E := E) β β' e)
    (fun e => PreSplitTwoSidedFib.push_id (E := E) e)
    (fun α α' _ e => PreSplitTwoSidedFib.push_comp (E := E) α α' e)
    (fun α _ _ β e => PreSplitTwoSidedFib.push_pull (E := E) α β e)

/-- **The split D2SFib of a split two-sided fibration**, on `ofProd E`. -/
@[instance_reducible]
def splitD2SFibOfTwoSided : SplitD2SFib (ofProd E) :=
  @SplitD2SFib.mk _ _ _ _ _ preSplitD2SFibOfTwoSided
    (fun e => SplitTwoSidedFib.pullLift_id (E := E) e)
    (fun β β' e => SplitTwoSidedFib.pullLift_comp (E := E) β β' e)
    (fun e => SplitTwoSidedFib.pushLift_id (E := E) e)
    (fun α α' _ e => SplitTwoSidedFib.pushLift_comp (E := E) α α' e)
    (fun α _ _ β e => SplitTwoSidedFib.pushLift_pullLift (E := E) α β e)

end ToD2SFib

/-! ## From D2SFibs to two-sided fibrations -/

section OfD2SFib

variable {E : Displayed.{v₃, u₃} (A × B)} [d : SplitD2SFib (ofProd E)]

/-- The chosen lifts of a D2SFib over `∫ (constCat A B)` are opcartesian for the projection to
`A`. -/
def isOpcartesianFst_pushLift {a a' : A} (α : a ⟶ a') {b : B} (e : E.Ob (a, b)) :
    IsOpcartesianFst (E := E) (α := α) (D2SFib.pushLift (C := ofProd E) α e) where
  desc {_} α' {_} g {_} χ := (D2SFib.isOpcartesianPushLift (C := ofProd E) α e).desc (f' := α') g χ
  desc_fac {_} α' {_} g {_} χ :=
    (D2SFib.isOpcartesianPushLift (C := ofProd E) α e).desc_fac (f' := α') g χ
  desc_uniq ψ h := (D2SFib.isOpcartesianPushLift (C := ofProd E) α e).desc_uniq ψ h

/-- **The chosen cartesian lifts of a D2SFib over `∫ (constCat A B)` are cartesian for the
projection to `B`**: a morphism `χ` into `e` over `(f, g ≫ β)` factors through the opcartesian
lift of `f` by a morphism over `(𝟙, g ≫ β)`, which factors through the vertical cartesian lift of
`β` by a morphism over `(𝟙, g)`. -/
def isCartesianSnd_pullLift {a : A} {b b' : B} (β : b ⟶ b') (e : E.Ob (a, b')) :
    IsCartesianSnd (E := E) (β := β) (D2SFib.pullLift (C := ofProd E) β e) where
  lift {_} f {_} g {e₀} χ :=
    D2SFib.pushLift (C := ofProd E) f e₀ ≫ᵈ
      (D2SFib.isCartesianPullLift (C := ofProd E) β e).lift g
        ((isOpcartesianFst_pushLift f e₀).desc (𝟙 a) (g ≫ β) χ)
  lift_fac {_} f {_} g {e₀} χ := by
    let H := isOpcartesianFst_pushLift (E := E) f e₀
    let K := D2SFib.isCartesianPullLift (C := ofProd E) β e
    exact (congrArg (D2SFib.pushLift (C := ofProd E) f e₀ ≫ᵈ ·)
      (K.lift_fac g (H.desc (𝟙 a) (g ≫ β) χ))).trans (H.desc_fac (𝟙 a) (g ≫ β) χ)
  lift_uniq {a₀ f b₀ g e₀ χ} ψ h := by
    let H := isOpcartesianFst_pushLift (E := E) f e₀
    let K := D2SFib.isCartesianPullLift (C := ofProd E) β e
    have hψ : ψ = D2SFib.pushLift (C := ofProd E) f e₀ ≫ᵈ H.desc (𝟙 a) g ψ :=
      (H.desc_fac (𝟙 a) g ψ).symm
    have h₁ : H.desc (𝟙 a) g ψ ≫ᵈ D2SFib.pullLift (C := ofProd E) β e =
        H.desc (𝟙 a) (g ≫ β) χ :=
      H.desc_uniq _ ((congrArg (· ≫ᵈ D2SFib.pullLift (C := ofProd E) β e) hψ).symm.trans h)
    exact hψ.trans (congrArg (D2SFib.pushLift (C := ofProd E) f e₀ ≫ᵈ ·) (K.lift_uniq _ h₁))

/-- The two-sided fibration of a D2SFib over `∫ (constCat A B)`: the same chosen lifts. -/
@[instance_reducible]
def twoSidedOfD2SFib : TwoSidedFib E where
  push α _ e := D2SFib.push (C := ofProd E) α e
  pushLift α _ e := D2SFib.pushLift (C := ofProd E) α e
  isOpcartesianPushLift α _ e := isOpcartesianFst_pushLift α e
  pull β e := D2SFib.pull (C := ofProd E) β e
  pullLift β e := D2SFib.pullLift (C := ofProd E) β e
  isCartesianPullLift β e := isCartesianSnd_pullLift β e

/-- The pre-split two-sided fibration of a split D2SFib. -/
@[instance_reducible]
def preSplitTwoSidedOfD2SFib : PreSplitTwoSidedFib E :=
  @PreSplitTwoSidedFib.mk _ _ _ _ _ twoSidedOfD2SFib
    (fun e => PreSplitD2SFib.push_id (C := ofProd E) e)
    (fun α α' _ e => PreSplitD2SFib.push_comp (C := ofProd E) α α' e)
    (fun e => PreSplitD2SFib.pull_id (C := ofProd E) e)
    (fun β β' e => PreSplitD2SFib.pull_comp (C := ofProd E) β β' e)
    (fun α _ _ β e => PreSplitD2SFib.push_pull (C := ofProd E) α β e)

/-- **The split two-sided fibration of a split D2SFib** over `∫ (constCat A B)`. -/
@[instance_reducible]
def splitTwoSidedOfD2SFib : SplitTwoSidedFib E :=
  @SplitTwoSidedFib.mk _ _ _ _ _ preSplitTwoSidedOfD2SFib
    (fun e => SplitD2SFib.pushLift_id (C := ofProd E) e)
    (fun α α' _ e => SplitD2SFib.pushLift_comp (C := ofProd E) α α' e)
    (fun e => ofProd_pullLift_id e)
    (fun β β' e => ofProd_pullLift_comp β β' e)
    (fun α _ _ β e => SplitD2SFib.pushLift_pullLift (C := ofProd E) α β e)

end OfD2SFib

/-! ## The equivalence -/

section Equiv

variable (E : Displayed.{v₃, u₃} (A × B))

/-- Split two-sided fibration structures are determined by their chosen lifts. -/
theorem SplitTwoSidedFib.ext {s s' : SplitTwoSidedFib E}
    (hpush : @TwoSidedFib.push _ _ _ _ E s.toPreSplitTwoSidedFib.toTwoSidedFib =
      @TwoSidedFib.push _ _ _ _ E s'.toPreSplitTwoSidedFib.toTwoSidedFib)
    (hpushLift : @TwoSidedFib.pushLift _ _ _ _ E s.toPreSplitTwoSidedFib.toTwoSidedFib ≍
      @TwoSidedFib.pushLift _ _ _ _ E s'.toPreSplitTwoSidedFib.toTwoSidedFib)
    (hpull : @TwoSidedFib.pull _ _ _ _ E s.toPreSplitTwoSidedFib.toTwoSidedFib =
      @TwoSidedFib.pull _ _ _ _ E s'.toPreSplitTwoSidedFib.toTwoSidedFib)
    (hpullLift : @TwoSidedFib.pullLift _ _ _ _ E s.toPreSplitTwoSidedFib.toTwoSidedFib ≍
      @TwoSidedFib.pullLift _ _ _ _ E s'.toPreSplitTwoSidedFib.toTwoSidedFib) : s = s' := by
  obtain @⟨@⟨⟨push, pushLift, isOpcart, pull, pullLift, isCart⟩, _, _, _, _, _⟩, _, _, _, _, _⟩ :=
    s
  obtain @⟨@⟨⟨push', pushLift', isOpcart', pull', pullLift', isCart'⟩, _, _, _, _, _⟩,
    _, _, _, _, _⟩ := s'
  change @push = @push' at hpush
  subst hpush
  change @pushLift ≍ @pushLift' at hpushLift
  obtain rfl := eq_of_heq hpushLift
  change @pull = @pull' at hpull
  subst hpull
  change @pullLift ≍ @pullLift' at hpullLift
  obtain rfl := eq_of_heq hpullLift
  obtain rfl : @isOpcart = @isOpcart' := by
    funext a a' α b e
    exact Subsingleton.elim _ _
  obtain rfl : @isCart = @isCart' := by
    funext a b b' β e
    exact Subsingleton.elim _ _
  rfl

/-- **Street's split two-sided fibrations are the split D2SFibs over constant families**: a
category over `A × B` is a split two-sided fibration exactly when it is a split D2SFib over
`∫ (constCat A B)`, the two structures having the same chosen lifts. -/
def splitD2SFibEquiv : SplitTwoSidedFib E ≃ SplitD2SFib (ofProd E) where
  toFun s := splitD2SFibOfTwoSided (s := s)
  invFun d := splitTwoSidedOfD2SFib (d := d)
  left_inv _ := SplitTwoSidedFib.ext E rfl HEq.rfl rfl HEq.rfl
  right_inv _ := SplitD2SFib.ext (D2SFib.ext rfl HEq.rfl rfl HEq.rfl)

end Equiv

/-! ## Profunctors -/

section Prof

variable (A B)

/-- **Profunctors are dependent profunctors over `constCat A B`**: the index category
`A ⋉ (const_B)ᵒᵖ` of the dependent profunctors over `constCat A B` is isomorphic to `A × Bᵒᵖ`, by
`⟨a, b⟩ ↦ (a, op b)`. -/
def prodOpIso : Cat.of (∫ (constCat A B ⋙ opFunctor')).Total ≅ Cat.of (A × Bᵒᵖ) where
  hom := Cat.Hom.ofFunctor
    { obj x := (x.1, Opposite.op x.2)
      map h := (h.base, Quiver.Hom.op h.fiber) }
  inv := Cat.Hom.ofFunctor
    { obj x := (∫ (constCat A B ⋙ opFunctor')).tot (a := x.1) x.2.unop
      map h := (∫ (constCat A B ⋙ opFunctor')).totalMk h.1 h.2.unop }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {A B}

/-- **Street's two-sided Grothendieck construction** of a profunctor `P : A × Bᵒᵖ ⥤ Cat`: the
unstraightening of `P` as a dependent profunctor over `constCat A B`, a category displayed over
`A × B`. -/
def twoSidedUnstraightening (P : A × Bᵒᵖ ⥤ Cat.{v₃, u₃}) : Displayed.{v₃, u₃} (A × B) :=
  toProd (D2SFib.Straightening.Unstraightening ((prodOpIso A B).hom.toFunctor ⋙ P))

/-- The unstraightening of a profunctor is the unstraightening of the dependent profunctor, as a
category doubly displayed over `∫ (constCat A B)`. -/
theorem ofProd_twoSidedUnstraightening (P : A × Bᵒᵖ ⥤ Cat.{v₃, u₃}) :
    ofProd (twoSidedUnstraightening P) =
      D2SFib.Straightening.Unstraightening ((prodOpIso A B).hom.toFunctor ⋙ P) :=
  rfl

/-- **The two-sided Grothendieck construction of a profunctor is a split two-sided fibration**,
through the split D2SFib of the unstraightening of a dependent profunctor. -/
instance (P : A × Bᵒᵖ ⥤ Cat.{v₃, u₃}) : SplitTwoSidedFib (twoSidedUnstraightening P) :=
  (splitD2SFibEquiv _).symm
    (D2SFib.Straightening.Unstraightening.instSplitD2SFib ((prodOpIso A B).hom.toFunctor ⋙ P))

end Prof

end DoubleDisplayed
