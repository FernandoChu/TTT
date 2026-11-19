import DoubleDisplayed.D2SFib.Push
import Displayed.Opfibration.TwoCategory
import TwoCategory.Factorization.DualComma.AWFS
import Tactic.KernelTactic

/-!
# D2SFibs are fibrations in the 2-category of split opfibrations

The paper's remark that D2SFibs are the fibrations in the 2-category of split opfibrations over
`A`, with the opcartesian functors as 1-cells. A split fibration in a 2-category with comma objects
is an algebra of the 2-monad `R'` of the dual comma AWFS (`TwoCategory.Factorization.DualComma`),
whose algebras in `Cat` are the split fibrations (`Displayed.Fibration.splitFibEquiv`). Here the
2-category is `SplitOpfibStr₂ A` (`Displayed/Opfibration/TwoCategory`), whose comma objects are
computed fibrewise.

For a split D2SFib `C` over a split opfibration `B` over `A`:

* the total `C.total`, whose objects over `a` are the pairs `⟨b, c⟩`, is a split opfibration over
  `A`, with the chosen lifts `⟨olift α b, pushLift α c⟩` (`totalSplitOpfib`), and the projection
  `q : C.total ⟶ B` preserves them: it is a 1-cell of `SplitOpfibStr₂ A` (`proj`), the arrow
  `qArr C`;
* the comma object `B/q` of `SplitOpfibStr₂ A` has the triples `(b, ⟨b', x⟩, β : b ⟶ b')` over `a`,
  and the action `act : B/q ⟶ C.total` sends `(b, ⟨b', x⟩, β)` to `⟨b, pull β x⟩` (`actObj`). On a
  morphism `(φ, ⟨g, θ⟩)` over `α`, it is the factorization of `pullLift β x ≫ θ` through
  `pullLift β' x'` over `φ` (`actMap`). Such factorizations exist and are unique although `φ` is
  not vertical (`pullLiftDesc`): the morphism factors through the opcartesian lift of `α` first,
  and then through the vertical cartesian lift of `β'`. The action preserves the chosen lifts: on
  objects by the interchange `push α (pull β x) = pull (pushMap α β) (push α x)`, and on lifts by
  its equation on lifts;
* the square `(act, 𝟙) : R' q ⟶ q` satisfies the unit and associativity laws of an `R'`-algebra
  (`actHom_unit`, `actHom_assoc`), by the splitness of the cartesian lifts and the uniqueness of
  factorizations.

So **every split D2SFib is a split fibration in `SplitOpfibStr₂ A`** (`ralg`), and its chosen
pullbacks and cartesian lifts are the action at `(b, ⟨b', x⟩, β)` and at the morphism
`(β, 𝟙) : (b, ⟨b', x⟩, β) ⟶ (b', ⟨b', x⟩, 𝟙)` (`pull_eq_act`, `pullLift_eq_act`), so that the
D2SFib is determined by its push structure and its algebra. The total split opfibration and `q`
only use the push structure (`D2SFib/Push`). Conversely, every `R'`-algebra on `q` comes from a
D2SFib with these pushforwards (`D2SFib/RAlgebraEquiv`).
-/

universe v₁ u₁ u

open CategoryTheory TwoCategory

namespace DoubleDisplayed.D2SFib

open Displayed

open scoped Displayed DoubleDisplayed

variable {A : Type u₁} [Category.{v₁} A] {B : SplitOpfibStr₂.{u} A}

/-! ## Factorizations through the cartesian lifts -/

section Factor

variable {C : DoubleDisplayed.{u, u} B.D}

/-- Transport of a doubly displayed morphism along an equation of `B`-morphisms. -/
def castOver {a a' : A} {α : a ⟶ a'} {b : B.D.Ob a} {b' : B.D.Ob a'} {g g' : b ⟶[α] b'}
    (h : g = g') {c : C.Ob b} {c' : C.Ob b'} (θ : c ⟶[[g]] c') : c ⟶[[g']] c' :=
  h ▸ θ

theorem castOver_heq {a a' : A} {α : a ⟶ a'} {b : B.D.Ob a} {b' : B.D.Ob a'} {g g' : b ⟶[α] b'}
    (h : g = g') {c : C.Ob b} {c' : C.Ob b'} (θ : c ⟶[[g]] c') : castOver h θ ≍ θ := by
  subst h
  rfl

/-- Composites of heterogeneously equal morphisms over equal `B`-morphisms, with a morphism on the
right, are heterogeneously equal. -/
theorem comp_heq_of_heq_left' {a a' a'' : A} {f : a ⟶ a'} {f' : a' ⟶ a''} {b : B.D.Ob a}
    {b' : B.D.Ob a'} {b'' : B.D.Ob a''} {k k' : b ⟶[f] b'} (hk : k = k') {l : b' ⟶[f'] b''}
    {c : C.Ob b} {c' : C.Ob b'} {c'' : C.Ob b''} {θ : c ⟶[[k]] c'} {θ' : c ⟶[[k']] c'}
    (h : θ ≍ θ') (ψ : c' ⟶[[l]] c'') : θ ≫ᵈᵈ ψ ≍ θ' ≫ᵈᵈ ψ := by
  subst hk
  cases h
  rfl

/-- Composites of heterogeneously equal morphisms over equal `B`-morphisms, with a morphism on the
left, are heterogeneously equal. -/
theorem comp_heq_of_heq_right' {a a' a'' : A} {f : a ⟶ a'} {f' : a' ⟶ a''} {b : B.D.Ob a}
    {b' : B.D.Ob a'} {b'' : B.D.Ob a''} {k : b ⟶[f] b'} {l l' : b' ⟶[f'] b''} (hl : l = l')
    {c : C.Ob b} {c' : C.Ob b'} {c'' : C.Ob b''} (θ : c ⟶[[k]] c') {ψ : c' ⟶[[l]] c''}
    {ψ' : c' ⟶[[l']] c''} (h : ψ ≍ ψ') : θ ≫ᵈᵈ ψ ≍ θ ≫ᵈᵈ ψ' := by
  subst hl
  cases h
  rfl

/-- Morphisms of the total of `C` with equal bases and heterogeneously equal fibres are equal. -/
theorem total_hom_ext {a a' : A} {α : a ⟶ a'} {x : C.total.Ob a} {y : C.total.Ob a'}
    {F G : x ⟶[α] y} (hb : F.base = G.base) (hf : F.fiber ≍ G.fiber) : F = G := by
  obtain ⟨Fb, Ff⟩ := F
  obtain ⟨Gb, Gf⟩ := G
  dsimp only at hb hf
  subst hb
  cases hf
  rfl

variable [SplitD2SFib C] {a a' : A} {α : a ⟶ a'} {b₀ : B.D.Ob a} {b b' : B.D.Ob a'}

/-- **The factorization through `pullLift β c` of a morphism over `h ≫ β`**, for any `h` over `α`:
through the opcartesian lift of `α` first, and then the vertical cartesian lift of `β`. -/
def pullLiftDesc (h : b₀ ⟶[α] b) (β : b ⟶[𝟙 a'] b') {c₀ : C.Ob b₀} {c : C.Ob b'}
    (χ : c₀ ⟶[[h ≫ᵈ β]] c) : c₀ ⟶[[h]] pull β c :=
  pushLift α c₀ ≫ᵈᵈ pullDesc β c (B.D.opcartesianFactor h) (push α c₀)
    ((isOpcartesianPushLift α c₀).desc (B.D.opcartesianFactor h ≫ᵈ β) χ)

theorem pullLiftDesc_fac (h : b₀ ⟶[α] b) (β : b ⟶[𝟙 a'] b') {c₀ : C.Ob b₀} {c : C.Ob b'}
    (χ : c₀ ⟶[[h ≫ᵈ β]] c) : pullLiftDesc h β χ ≫ᵈᵈ pullLift β c = χ :=
  (congrArg (pushLift α c₀ ≫ᵈᵈ ·) (pullDesc_fac β c _ _ _)).trans
    ((isOpcartesianPushLift α c₀).desc_fac (B.D.opcartesianFactor h ≫ᵈ β) χ)

theorem pullLiftDesc_uniq (h : b₀ ⟶[α] b) (β : b ⟶[𝟙 a'] b') {c₀ : C.Ob b₀} {c : C.Ob b'}
    {χ : c₀ ⟶[[h ≫ᵈ β]] c} (ψ : c₀ ⟶[[h]] pull β c) (hψ : ψ ≫ᵈᵈ pullLift β c = χ) :
    ψ = pullLiftDesc h β χ := by
  let H := isOpcartesianPushLift (C := C) α c₀
  have e₁ : ψ = pushLift α c₀ ≫ᵈᵈ H.desc (B.D.opcartesianFactor h) ψ :=
    (H.desc_fac (B.D.opcartesianFactor h) ψ).symm
  have e₂ : H.desc (B.D.opcartesianFactor h) ψ ≫ᵈᵈ pullLift β c =
      H.desc (B.D.opcartesianFactor h ≫ᵈ β) χ :=
    H.desc_uniq _ ((congrArg (· ≫ᵈᵈ pullLift β c) e₁).symm.trans hψ)
  exact e₁.trans (congrArg (pushLift α c₀ ≫ᵈᵈ ·) (pullDesc_uniq β c _ _ _ e₂))

/-- Morphisms into `pull β c` over the same `B`-morphism are equal if they agree after
`pullLift β c`. -/
theorem pullLift_hom_ext {h : b₀ ⟶[α] b} {β : b ⟶[𝟙 a'] b'} {c₀ : C.Ob b₀} {c : C.Ob b'}
    {ψ₁ ψ₂ : c₀ ⟶[[h]] pull β c} (e : ψ₁ ≫ᵈᵈ pullLift β c = ψ₂ ≫ᵈᵈ pullLift β c) : ψ₁ = ψ₂ :=
  (pullLiftDesc_uniq h β ψ₁ rfl).trans (pullLiftDesc_uniq h β ψ₂ e.symm).symm

end Factor

/-! ## The total split opfibration -/

section Total

variable (C : DoubleDisplayed.{u, u} B.D) [SplitD2SPush C]

/-- The chosen opcartesian lifts of the total of a D2SFib, or of a split opfibration half
(`D2SFib/Push`): `⟨olift α b, pushLift α c⟩`. The factorization of `⟨g, θ⟩` is that of `g` through
`olift α b`, with that of `θ`, transported along the factorization of `g`, through
`pushLift α c`. -/
@[instance_reducible]
def totalOpfib : Opfib C.total where
  push α x := ⟨B.D.push α x.1, D2SPush.push α x.2⟩
  olift α x := ⟨B.D.olift α x.1, D2SPush.pushLift α x.2⟩
  isOpcartesianOlift α x :=
    let H := B.D.isOpcartesianOlift α x.1
    let K := D2SPush.isOpcartesianPushLift (C := C) α x.2
    { desc := fun α' _ χ =>
        ⟨H.desc α' χ.base, K.desc (H.desc α' χ.base) (castOver (H.desc_fac α' χ.base).symm χ.fiber)⟩
      desc_fac := fun α' _ χ => total_hom_ext (H.desc_fac α' χ.base)
        ((heq_of_eq (K.desc_fac _ _)).trans (castOver_heq _ _))
      desc_uniq := fun {_ α' _ χ} ψ h => by
        obtain ⟨ψb, ψf⟩ := ψ
        obtain rfl : ψb = H.desc α' χ.base := H.desc_uniq ψb (congrArg Total.Hom.base h)
        exact congrArg (Total.Hom.mk _) (K.desc_uniq ψf (eq_of_heq
          ((congr_arg_heq Total.Hom.fiber h).trans (castOver_heq _ _).symm))) }

/-- **The total of a split D2SFib, or of a split opfibration half, is a split opfibration over
`A`.** -/
instance totalSplitOpfib : SplitOpfib C.total :=
  @SplitOpfib.mk _ _ _ (@PreSplitOpfib.mk _ _ _ (totalOpfib C) (fun _ => rfl)
    (fun _ _ _ => rfl)) (fun _ => rfl) (fun _ _ _ => by kernel_rfl')

/-- The total of a split D2SFib, an object of `SplitOpfibStr₂ A`. -/
def totalObj : SplitOpfibStr₂.{u} A :=
  ⟨C.total⟩

/-- **The projection `q : C.total ⟶ B`**, a 1-cell of `SplitOpfibStr₂ A`: it preserves the chosen
lifts by `rfl`. -/
def proj : totalObj C ⟶ B where
  toPre :=
    { obj x := x.1
      map φ := φ.base }

/-- The projection, as an arrow of `SplitOpfibStr₂ A`. -/
def qArr : Arr (SplitOpfibStr₂.{u} A) :=
  ⟨totalObj C, B, proj C⟩

end Total

/-! ## The action -/

section Action

variable (C : DoubleDisplayed.{u, u} B.D) [SplitD2SFib C]

/-- The objects of the comma object `B/q`: triples `(b, ⟨b', x⟩, β : b ⟶ b')`. -/
abbrev CommaOb (a : A) :=
  (DualComma.commaObj (qArr C)).D.Ob a

/-- The action on objects: `(b, ⟨b', x⟩, β) ↦ ⟨b, pull β x⟩`. -/
def actObj {a : A} (c : CommaOb C a) : C.total.Ob a :=
  ⟨c.left, pull (C := C) c.hom c.right.2⟩

/-- The action on morphisms: `(φ, ⟨g, θ⟩)` over `α` goes to the factorization of
`pullLift β x ≫ θ` through `pullLift β' x'`, over `φ`. -/
def actMap {a a' : A} {α : a ⟶ a'} {c : CommaOb C a} {c' : CommaOb C a'}
    (φ : c ⟶[α] c') : actObj C c ⟶[α] actObj C c' :=
  ⟨φ.left, pullLiftDesc (C := C) φ.left c'.hom
    (castOver φ.w.symm (pullLift (C := C) c.hom c.right.2 ≫ᵈᵈ φ.right.fiber))⟩

/-- The defining property of `actMap φ`. -/
theorem actMap_comp_pullLift {a a' : A} {α : a ⟶ a'} {c : CommaOb C a} {c' : CommaOb C a'}
    (φ : c ⟶[α] c') :
    (actMap C φ).fiber ≫ᵈᵈ pullLift (C := C) c'.hom c'.right.2 ≍
      pullLift (C := C) c.hom c.right.2 ≫ᵈᵈ φ.right.fiber :=
  (heq_of_eq (pullLiftDesc_fac (C := C) φ.left c'.hom _)).trans (castOver_heq _ _)

/-- Morphisms into `actObj c` with the same base are equal if they agree after the chosen
cartesian lift. -/
theorem actObj_hom_ext {a a' : A} {α : a ⟶ a'} {x : C.total.Ob a} {c : CommaOb C a'}
    {F G : x ⟶[α] actObj C c} (hb : F.base = G.base)
    (h : F.fiber ≫ᵈᵈ pullLift (C := C) c.hom c.right.2 ≍
      G.fiber ≫ᵈᵈ pullLift (C := C) c.hom c.right.2) : F = G := by
  obtain ⟨Fb, Ff⟩ := F
  obtain ⟨Gb, Gf⟩ := G
  dsimp only at hb
  subst hb
  exact congrArg (Total.Hom.mk Fb) (pullLift_hom_ext (eq_of_heq h))

theorem actMap_id {a : A} (c : CommaOb C a) : actMap C (𝟙ᵈ c) = 𝟙ᵈ (actObj C c) :=
  actObj_hom_ext C rfl ((actMap_comp_pullLift C (𝟙ᵈ c)).trans HEq.rfl)

theorem actMap_comp {a a' a'' : A} {α : a ⟶ a'} {α' : a' ⟶ a''} {c : CommaOb C a}
    {c' : CommaOb C a'} {c'' : CommaOb C a''} (φ : c ⟶[α] c') (ψ : c' ⟶[α'] c'') :
    actMap C (φ ≫ᵈ ψ) = actMap C φ ≫ᵈ actMap C ψ := by
  refine actObj_hom_ext C rfl ?_
  have h₁ := comp_heq_of_heq_left' φ.w.symm (actMap_comp_pullLift C φ).symm ψ.right.fiber
  have h₂ := comp_heq_of_heq_right' ψ.w.symm (actMap C φ).fiber (actMap_comp_pullLift C ψ).symm
  exact (actMap_comp_pullLift C (φ ≫ᵈ ψ)).trans (h₁.trans h₂)

/-- **The action `act : B/q ⟶ C.total`**, a 1-cell of `SplitOpfibStr₂ A`: it preserves the chosen
lifts, on objects by the interchange rule `push_pull`, and on lifts by `pushLift_pullLift`. -/
def act : DualComma.commaObj (qArr C) ⟶ totalObj C where
  toPre :=
    { obj c := actObj C c
      map φ := actMap C φ
      map_id c := actMap_id C c
      map_comp φ ψ := actMap_comp C φ ψ }
  map_olift α c := actObj_hom_ext C rfl ((actMap_comp_pullLift C _).trans
    (heq_of_eq (SplitD2SFib.pushLift_pullLift (C := C) α c.hom c.right.2)))

/-- The action, the square `(act, 𝟙) : R' q ⟶ q` of `Arr (SplitOpfibStr₂ A)`. -/
def actHom : DualComma.rMonad.T.obj (qArr C) ⟶ qArr C :=
  ⟨act C, 𝟙 B, rfl⟩

/-- The unit law of the action: `pull (𝟙 b) x = x` and `pullLift (𝟙 b) x = 𝟙`. -/
theorem actHom_unit : DualComma.rMonad.η (qArr C) ≫ actHom C = 𝟙 (qArr C) := by
  refine Arr.Hom.ext (OpcartesianFunctor.ext (DispFunctor.ext (fun _ => rfl) fun φ => ?_)) rfl
  exact heq_of_eq (actObj_hom_ext C rfl
    (by kernel_exact actMap_comp_pullLift C ((DualComma.lMap (qArr C)).toPre.map φ)))

/-- The associativity law of the action on morphisms, on explicit components: for a morphism `Ψ`
of `B/R'q`, the action at `μ Ψ` is the action at `R' act Ψ`. -/
theorem actMap_assoc {a a' : A} {α : a ⟶ a'}
    {X : SplitOpfibStr₂.CommaOb (𝟙 B) (DualComma.cone (qArr C)).left a}
    {Y : SplitOpfibStr₂.CommaOb (𝟙 B) (DualComma.cone (qArr C)).left a'}
    (Ψ : SplitOpfibStr₂.CommaHom α X Y) :
    actMap C (c := ⟨X.left, X.right.right, X.hom ≫ᵈ X.right.hom⟩)
        (c' := ⟨Y.left, Y.right.right, Y.hom ≫ᵈ Y.right.hom⟩)
        ⟨Ψ.left, Ψ.right.right, (congrArg (· ≫ᵈ Y.right.hom) Ψ.w).trans
          (congrArg (X.hom ≫ᵈ ·) Ψ.right.w)⟩ =
      actMap C (c := ⟨X.left, actObj C X.right, X.hom⟩) (c' := ⟨Y.left, actObj C Y.right, Y.hom⟩)
        ⟨Ψ.left, actMap C Ψ.right, Ψ.w⟩ := by
  refine actObj_hom_ext C rfl ((actMap_comp_pullLift C _).trans ?_)
  have h₁ := comp_heq_of_heq_right' Ψ.right.w (pullLift (C := C) X.hom (actObj C X.right).2)
    (actMap_comp_pullLift C Ψ.right)
  have h₂ := comp_heq_of_heq_left' Ψ.w
    (actMap_comp_pullLift C (c := ⟨X.left, actObj C X.right, X.hom⟩)
      (c' := ⟨Y.left, actObj C Y.right, Y.hom⟩) ⟨Ψ.left, actMap C Ψ.right, Ψ.w⟩)
    (pullLift (C := C) Y.right.hom Y.right.right.2)
  kernel_exact h₁.symm.trans h₂.symm

/-- The associativity law of the action: `pull (γ ≫ β) x = pull γ (pull β x)`, and the
corresponding equation of morphisms, by the uniqueness of factorizations. -/
theorem actHom_assoc : DualComma.rMonad.μ (qArr C) ≫ actHom C =
    DualComma.rMonad.T.map (actHom C) ≫ actHom C := by
  refine Arr.Hom.ext (OpcartesianFunctor.ext (DispFunctor.ext (fun _ => by kernel_rfl')
    fun Ψ => ?_)) rfl
  kernel_exact heq_of_eq (actMap_assoc C Ψ)

/-- **A split D2SFib is a split fibration in the 2-category of split opfibrations over `A`**: the
projection `q : C.total ⟶ B` is an algebra of the 2-monad `R'` of the dual comma AWFS on
`SplitOpfibStr₂ A`, with action `(b, ⟨b', x⟩, β) ↦ ⟨b, pull β x⟩`. -/
def ralg : DualComma.RAlg (SplitOpfibStr₂.{u} A) where
  obj := qArr C
  act := actHom C
  unit := actHom_unit C
  assoc := actHom_assoc C

/-! ## The D2SFib is determined by its algebra

Its chosen pushforwards are the chosen lifts of the object `C.total` of `SplitOpfibStr₂ A`, and its
chosen pullbacks and cartesian lifts are the action at objects and morphisms of `B/q`. -/

/-- The chosen pullbacks are the action on objects. -/
theorem pull_eq_act {a : A} {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b') :
    (⟨b, pull β x⟩ : C.total.Ob a) = (act C).toPre.obj (⟨b, ⟨b', x⟩, β⟩ : CommaOb C a) :=
  rfl

/-- The morphism `(β, 𝟙) : (b, ⟨b', x⟩, β) ⟶ (b', ⟨b', x⟩, 𝟙)` of `B/q`, over `𝟙 a`. -/
def counitHom {a : A} {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b') :
    (DualComma.commaObj (qArr C)).D.Hom (𝟙 a) (⟨b, ⟨b', x⟩, β⟩ : CommaOb C a)
      (⟨b', ⟨b', x⟩, 𝟙ᵈ b'⟩ : CommaOb C a) :=
  ⟨β, 𝟙ᵈ _, rfl⟩

/-- The chosen cartesian lifts are the action at `(β, 𝟙)`. -/
theorem pullLift_eq_act {a : A} {b b' : B.D.Ob a} (β : b ⟶[𝟙 a] b') (x : C.Ob b') :
    ((act C).toPre.map (counitHom C β x)).fiber = pullLift β x :=
  (pullLiftDesc_uniq (C := C) β (𝟙ᵈ b') (pullLift β x) (eq_of_heq (castOver_heq _ _).symm)).symm

end Action

end DoubleDisplayed.D2SFib
