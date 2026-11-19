import DoubleDisplayed.D2SFib.Basic

/-!
# The opfibration half of a D2SFib

A D2SFib (`D2SFib/Basic`) has two halves: chosen opcartesian lifts over the chosen lifts of `B`,
which make the total of `C` a split opfibration over `A`, and chosen cartesian lifts of the
vertical morphisms of `B`, which make each fibre of `C` a split fibration, the two interchanging.
This file isolates the first half, `D2SPush C`, so that the second can be compared with other
structures for a fixed first half: the D2SFibs with given pushforwards are the fibrations in the
2-category of split opfibrations over `A` (`D2SFib/RAlgebraEquiv`).

As for D2SFibs, there are three classes: `D2SPush` (cloven), `PreSplitD2SPush`, whose equations
on objects are rewrite rules, and `SplitD2SPush`, whose equations on lifts are rules too. A split
D2SFib has a split push half (`SplitD2SFib.toSplitD2SPush`), whose fields are those of the D2SFib.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace DoubleDisplayed

open CategoryTheory Displayed

open scoped Displayed DoubleDisplayed

variable {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A} [SplitOpfib B]

/-- The opfibration half of a D2SFib (cloven): chosen opcartesian lifts over the chosen lifts of
`B`. -/
class D2SPush (C : DoubleDisplayed.{v₃, u₃} B) where
  /-- Chosen pushforward along `α : a ⟶ a'`, over `B`'s pushforward `B.push`. -/
  push : {a a' : A} → (α : a ⟶ a') → {b : B.Ob a} → C.Ob b → C.Ob (B.push α b)
  /-- Chosen opcartesian lift over `B.olift α b`. -/
  pushLift : ∀ {a a' : A} (α : a ⟶ a') {b : B.Ob a} (c : C.Ob b), c ⟶[[B.olift α b]] push α c
  /-- The chosen pushforward lifts are opcartesian over `B`. -/
  isOpcartesianPushLift : ∀ {a a' : A} (α : a ⟶ a') {b : B.Ob a} (c : C.Ob b),
    DoubleDisplayed.IsOpcartesian (pushLift α c)

/-- A pre-split opfibration half: the chosen pushforwards are strictly functorial on objects. These
axioms are rewrite rules. -/
class PreSplitD2SPush (C : DoubleDisplayed.{v₃, u₃} B) extends D2SPush C where
  push_id : ∀ {a : A} {b : B.Ob a} (c : C.Ob b), push (𝟙 a) c = c := by intros; rfl
  push_comp : ∀ {a a' a'' : A} (α : a ⟶ a') (α' : a' ⟶ a'') {b : B.Ob a} (c : C.Ob b),
    push (α ≫ α') c = push α' (push α c) := by intros; rfl

attribute [rewrite_rule] PreSplitD2SPush.push_id PreSplitD2SPush.push_comp

/-- **The split opfibration half of a D2SFib**: the chosen opcartesian lifts are strictly
functorial. As for `SplitD2SFib`, the pre-split structure is an instance field. -/
class SplitD2SPush (C : DoubleDisplayed.{v₃, u₃} B) where
  /-- The underlying pre-split opfibration half. -/
  [toPreSplitD2SPush : PreSplitD2SPush C]
  pushLift_id : ∀ {a : A} {b : B.Ob a} (c : C.Ob b), D2SPush.pushLift (𝟙 a) c = C.id c := by
    intros; rfl
  pushLift_comp : ∀ {a a' a'' : A} (α : a ⟶ a') (α' : a' ⟶ a'') {b : B.Ob a} (c : C.Ob b),
    D2SPush.pushLift (α ≫ α') c =
      D2SPush.pushLift α c ≫ᵈᵈ D2SPush.pushLift α' (D2SPush.push α c) := by
    intros; rfl

attribute [instance_reducible, instance] SplitD2SPush.toPreSplitD2SPush

attribute [rewrite_rule] SplitD2SPush.pushLift_id SplitD2SPush.pushLift_comp

/-- **The opfibration half of a split D2SFib**, with its chosen pushforwards and lifts. -/
@[instance_reducible]
instance SplitD2SFib.toSplitD2SPush (C : DoubleDisplayed.{v₃, u₃} B) [SplitD2SFib C] :
    SplitD2SPush C :=
  @SplitD2SPush.mk _ _ _ _ C
    (@PreSplitD2SPush.mk _ _ _ _ C
      ⟨D2SFib.push, D2SFib.pushLift, D2SFib.isOpcartesianPushLift⟩ (by intros; rfl)
      (by intros; rfl))
    (by intros; rfl) (by intros; rfl)

/-- Split opfibration halves are determined by their chosen pushforwards and lifts. -/
theorem SplitD2SPush.ext {C : DoubleDisplayed.{v₃, u₃} B} {s s' : SplitD2SPush C}
    (hpush : @D2SPush.push _ _ _ _ C s.toPreSplitD2SPush.toD2SPush =
      @D2SPush.push _ _ _ _ C s'.toPreSplitD2SPush.toD2SPush)
    (hpushLift : @D2SPush.pushLift _ _ _ _ C s.toPreSplitD2SPush.toD2SPush ≍
      @D2SPush.pushLift _ _ _ _ C s'.toPreSplitD2SPush.toD2SPush) : s = s' := by
  obtain @⟨@⟨⟨push, pushLift, isOpcart⟩, _, _⟩, _, _⟩ := s
  obtain @⟨@⟨⟨push', pushLift', isOpcart'⟩, _, _⟩, _, _⟩ := s'
  change @push = @push' at hpush
  subst hpush
  change @pushLift ≍ @pushLift' at hpushLift
  obtain rfl := eq_of_heq hpushLift
  obtain rfl : @isOpcart = @isOpcart' := by
    funext a a' α b c
    exact Subsingleton.elim _ _
  rfl

end DoubleDisplayed
