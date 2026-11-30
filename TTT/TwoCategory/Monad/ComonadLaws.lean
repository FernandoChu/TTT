import TwoCategory.Monad.Basic
import Tactic.KernelTactic

/-!
# The laws of 2-comonads as rules

The counit and coassociativity laws of 2-comonads (`TwoCategory.Monad.Basic`), their whiskered
forms, their images by `T`, and the naturality of `ε` mapped by `T` are rules from here on, as the
unit laws of 2-monads are from the end of `Basic`. They are declared in this file rather than in
`Basic`, so that only the files using them see them: the `L`-coalgebras of the comma AWFS
(`TwoCategory/Factorization/SplitOpfib/Coalgebras`).
-/

open CategoryTheory Bicategory

universe w v u

namespace CategoryTheory.TwoCategory

variable {C : Type u} [TwoCategory.{w, v} C]

/-! ## The laws of a 2-comonad, whiskered and mapped by `T` -/

namespace PreTwoComonad

variable (M : PreTwoComonad C)

attribute [rewrite_rule] PreTwoComonad.counit_left PreTwoComonad.counit_right
  PreTwoComonad.coassoc

@[rewrite_rule]
theorem counit_left_assoc {x z : C} (k : M.T.obj x ⟶ z) : M.δ x ≫ M.ε (M.T.obj x) ≫ k = k :=
  congrArg (· ≫ k) (M.counit_left x)

@[rewrite_rule]
theorem counit_right_assoc {x z : C} (k : M.T.obj x ⟶ z) : M.δ x ≫ M.T.map (M.ε x) ≫ k = k :=
  congrArg (· ≫ k) (M.counit_right x)

@[rewrite_rule]
theorem coassoc_assoc {x z : C} (k : M.T.obj (M.T.obj (M.T.obj x)) ⟶ z) :
    M.δ x ≫ M.δ (M.T.obj x) ≫ k = M.δ x ≫ M.T.map (M.δ x) ≫ k :=
  congrArg (· ≫ k) (M.coassoc x)

@[rewrite_rule]
theorem whiskerLeft_coassoc {x z : C} {k k' : M.T.obj (M.T.obj (M.T.obj x)) ⟶ z} (β : k ⟶ k') :
    M.δ x ◁ M.δ (M.T.obj x) ◁ β = M.δ x ◁ M.T.map (M.δ x) ◁ β :=
  eq_of_heq (whiskerLeft_congr (M.coassoc x) β)

@[rewrite_rule]
theorem whiskerRight_coassoc {w x : C} {u u' : w ⟶ M.T.obj x} (β : u ⟶ u') :
    β ▷ M.δ x ▷ M.δ (M.T.obj x) = β ▷ M.δ x ▷ M.T.map (M.δ x) :=
  eq_of_heq (whiskerRight_congr β (M.coassoc x))

@[rewrite_rule]
theorem whiskerLeft_counit_left {x z : C} {k k' : M.T.obj x ⟶ z} (β : k ⟶ k') :
    M.δ x ◁ M.ε (M.T.obj x) ◁ β = β :=
  eq_of_heq (whiskerLeft_congr (M.counit_left x) β)

@[rewrite_rule]
theorem whiskerLeft_counit_right {x z : C} {k k' : M.T.obj x ⟶ z} (β : k ⟶ k') :
    M.δ x ◁ M.T.map (M.ε x) ◁ β = β :=
  eq_of_heq (whiskerLeft_congr (M.counit_right x) β)

@[rewrite_rule]
theorem whiskerRight_counit_left {w x : C} {u u' : w ⟶ M.T.obj x} (β : u ⟶ u') :
    β ▷ M.δ x ▷ M.ε (M.T.obj x) = β :=
  eq_of_heq (whiskerRight_congr β (M.counit_left x))

@[rewrite_rule]
theorem whiskerRight_counit_right {w x : C} {u u' : w ⟶ M.T.obj x} (β : u ⟶ u') :
    β ▷ M.δ x ▷ M.T.map (M.ε x) = β :=
  eq_of_heq (whiskerRight_congr β (M.counit_right x))

/-- The counit law `δ_x ≫ ε_{T x} = 𝟙`, mapped by `T`. -/
@[rewrite_rule]
theorem map_counit_left (x : C) : M.T.map (M.δ x) ≫ M.T.map (M.ε (M.T.obj x)) = 𝟙 _ := by
  kernel_exact congrArg M.T.map (M.counit_left x)

/-- The counit law `δ_x ≫ T ε_x = 𝟙`, mapped by `T`. -/
@[rewrite_rule]
theorem map_counit_right (x : C) : M.T.map (M.δ x) ≫ M.T.map (M.T.map (M.ε x)) = 𝟙 _ := by
  kernel_exact congrArg M.T.map (M.counit_right x)

@[rewrite_rule]
theorem map_counit_left_assoc {x z : C} (k : M.T.obj (M.T.obj x) ⟶ z) :
    M.T.map (M.δ x) ≫ M.T.map (M.ε (M.T.obj x)) ≫ k = k :=
  congrArg (· ≫ k) (M.map_counit_left x)

@[rewrite_rule]
theorem map_counit_right_assoc {x z : C} (k : M.T.obj (M.T.obj x) ⟶ z) :
    M.T.map (M.δ x) ≫ M.T.map (M.T.map (M.ε x)) ≫ k = k :=
  congrArg (· ≫ k) (M.map_counit_right x)

@[rewrite_rule]
theorem whiskerLeft_map_counit_left {x z : C} {k k' : M.T.obj (M.T.obj x) ⟶ z} (β : k ⟶ k') :
    M.T.map (M.δ x) ◁ M.T.map (M.ε (M.T.obj x)) ◁ β = β :=
  eq_of_heq (whiskerLeft_congr (M.map_counit_left x) β)

@[rewrite_rule]
theorem whiskerLeft_map_counit_right {x z : C} {k k' : M.T.obj (M.T.obj x) ⟶ z} (β : k ⟶ k') :
    M.T.map (M.δ x) ◁ M.T.map (M.T.map (M.ε x)) ◁ β = β :=
  eq_of_heq (whiskerLeft_congr (M.map_counit_right x) β)

@[rewrite_rule]
theorem whiskerRight_map_counit_left {w x : C} {u u' : w ⟶ M.T.obj (M.T.obj x)} (β : u ⟶ u') :
    β ▷ M.T.map (M.δ x) ▷ M.T.map (M.ε (M.T.obj x)) = β :=
  eq_of_heq (whiskerRight_congr β (M.map_counit_left x))

@[rewrite_rule]
theorem whiskerRight_map_counit_right {w x : C} {u u' : w ⟶ M.T.obj (M.T.obj x)} (β : u ⟶ u') :
    β ▷ M.T.map (M.δ x) ▷ M.T.map (M.T.map (M.ε x)) = β :=
  eq_of_heq (whiskerRight_congr β (M.map_counit_right x))

/-- The naturality of `ε`, mapped by `T`: the two normal forms of `T (T m ≫ ε y)` agree. -/
@[rewrite_rule]
theorem map_ε_naturality {x y : C} (m : x ⟶ y) :
    M.T.map (M.T.map m) ≫ M.T.map (M.ε y) = M.T.map (M.ε x) ≫ M.T.map m := by
  kernel_exact congrArg M.T.map (M.ε_naturality m)

@[rewrite_rule]
theorem map_ε_naturality_assoc {x y z : C} (m : x ⟶ y) (k : M.T.obj y ⟶ z) :
    M.T.map (M.T.map m) ≫ M.T.map (M.ε y) ≫ k = M.T.map (M.ε x) ≫ M.T.map m ≫ k :=
  congrArg (· ≫ k) (M.map_ε_naturality m)

end PreTwoComonad

end CategoryTheory.TwoCategory
