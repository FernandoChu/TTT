import ComprehensionCategory.Model.OverCat.Cat.Basic
import ComprehensionCategory.Model.OverCat.CatOp.Basic
import ComprehensionCategory.Term
import CategoryTheory.Discrete
import ComprehensionCategory.Model.OverCat.Discrete.OpFunctor
import Tactic.KernelTactic

/-!
# ◇-Swap: the types in the empty context

The empty context `ctx₀` is the category `discrete' PUnit` with one object, terminal in `Cat`
(`isTerminalDiscrete'PUnit`). It is its own opposite, `Op' ctx₀ = ctx₀`, by `propext`, as every
`discrete' S` is (`op'_ctx₀`): its morphisms `x ⟶ y` and `y ⟶ x` are the proofs of `x = y` and of
`y = x`. The contravariant types of the empty context, the functors `Op' ctx₀ ⥤ Cat`, are therefore
the covariant ones, the functors `ctx₀ ⥤ Cat`: the two types are equal (`ty_ctx₀_eq`). This is
◇-Swap-Ty. The equality does not compute, so a type `A` of the category model is also given as the
type `swapTy A` of the contravariant one with the same values, which is `A` across the equality
(`swapTy_heq`).

The comprehensions agree on these types. The unstraightenings `∫⁻ (swapTy A)` and `∫ A` are equal
(`unstraighten_swapTy`): both have the objects of `A ⟨⟩` over `⟨⟩`, and the morphisms of `A ⟨⟩` over
the only morphism of `ctx₀`, which the covariant model writes `A f x ⟶ y` and the contravariant one
`x ⟶ A f y`, `A f` being the identity. So the comprehensions are equal,
`CatOpModel.compr.obj (swapTy A) = CatModel.compr.obj A` (`compr_swapTy`), also across the equality
of types (`compr_cast_ty_ctx₀`).

None of these equalities hold by `rfl`: `A.map f` is the identity for every morphism `f` of `ctx₀`,
which is `𝟙 ⟨⟩` by eta, but the rule `Functor.map_id` only rewrites `A.map (𝟙 ⟨⟩)`, and the rules
rewrite `A.map (𝟙 ⟨⟩)` before the elaborator can compare it with `A.map f`. So the proofs take the
objects of `ctx₀` apart and rewrite `f` to `𝟙 ⟨⟩` (`discrete'_hom_ext`), after which the rules
apply.
-/

universe u

namespace ComprehensionCategory.OverCat

open CategoryTheory Opposite Displayed Opfibration.Straightening Fibration.Straightening

open scoped Displayed

/-- **The empty context** `⋄`: the category `discrete' PUnit` with one object, terminal in `Cat`
(`isTerminalDiscrete'PUnit`). -/
abbrev ctx₀ : Cat.{u, u} :=
  discrete' PUnit.{u + 1}

/-- The object of the empty context. -/
abbrev pt₀ : ctx₀.{u} :=
  PUnit.unit

/-! ## Types -/

/-- **The empty context is its own opposite**, by `propext`: its morphisms `x ⟶ y` and `y ⟶ x` are
the proofs of `x = y` and of `y = x`. -/
theorem op'_ctx₀ : Op' ctx₀.{u} = ctx₀ :=
  congrArg (@Cat.of PUnit) (DiscreteModel.opCategory'_discreteCategory' PUnit)

/-- **The contravariant types in the empty context are the covariant ones**: an equality of types,
from `op'_ctx₀`. -/
theorem ty_ctx₀_eq : ICatOpLax.{u, u, u, u}.Ty ctx₀ = ICatLax.{u, u, u, u}.Ty ctx₀ :=
  congrArg (fun C : Cat.{u, u} => C ⥤ Cat.{u, u}) op'_ctx₀

/-- **◇-Swap on types**: a type of the category model in the empty context, `A : ctx₀ ⥤ Cat`, as
a type of the contravariant one, with the same values, and the transport along the unique morphism
of `ctx₀`. -/
def swapTy (A : ICatLax.{u, u}.Ty ctx₀) : ICatOpLax.{u, u}.Ty ctx₀ :=
  Functor.mkOp A.obj (fun {a a'} _ => A.map (⟨⟨Subsingleton.elim (α := PUnit) a' a⟩⟩ : a' ⟶ a))
    (fun a => (congrArg A.map (discrete'_hom_ext _ _)).trans (A.map_id a))
    (fun _ _ => (congrArg A.map (discrete'_hom_ext _ _)).trans (A.map_comp _ _))

/-- Two functors into `Cat`, out of `ctx₀` and out of a category equal to it, are heterogeneously
equal if they are constant at the same category with identity transports. -/
theorem heq_of_const {C : Cat.{u, u}} (h : C = ctx₀.{u}) {K : Cat.{u, u}} (F : C ⥤ Cat.{u, u})
    (G : ctx₀.{u} ⥤ Cat.{u, u}) (hF : ∀ x, F.obj x = K) (hG : ∀ x, G.obj x = K)
    (hFm : ∀ {x y : C} (f : x ⟶ y), F.map f ≍ 𝟙 K)
    (hGm : ∀ {x y : ctx₀.{u}} (f : x ⟶ y), G.map f ≍ 𝟙 K) :
    F ≍ G := by
  subst h
  exact heq_of_eq (CategoryTheory.Functor.hext (fun x => (hF x).trans (hG x).symm)
    fun _ _ f => (hFm f).trans (hGm f).symm)

/-- The transports of a type in the empty context are identities. -/
theorem map_ctx₀_heq (A : ICatLax.{u, u}.Ty ctx₀.{u}) {x y : ctx₀.{u}} (f : x ⟶ y) :
    A.map f ≍ 𝟙 (A.obj pt₀) := by
  cases x; cases y
  exact heq_of_eq ((congrArg A.map (discrete'_hom_ext _ _)).trans (A.map_id _))

/-- **◇-Swap on types is the identity**: across the equality of types `ty_ctx₀_eq`, `swapTy A` is
`A`. -/
theorem swapTy_heq (A : ICatLax.{u, u}.Ty ctx₀.{u}) : swapTy A ≍ A :=
  heq_of_const op'_ctx₀ (swapTy A) A (K := A.obj pt₀) (fun _ => rfl) (fun _ => rfl)
    (fun {x y} _ => by cases x; cases y; exact map_ctx₀_heq A _) (map_ctx₀_heq A)

/-! ## The comprehensions -/

section Compr

variable (A : ICatLax.{u, u}.Ty ctx₀)

/-- The morphisms of the unstraightenings of `swapTy A` and of `A` are the same: over the identity,
the only morphism of `ctx₀`, both are the morphisms of `A ⟨⟩`. -/
theorem unstraighten_swapTy_hom : @(∫⁻ (swapTy A)).Hom = @(∫ A).Hom := by
  funext a a' f x y
  cases a; cases a'
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
  rfl

/-- **The unstraightenings of `swapTy A` and of `A` are equal**: they have the same objects and
morphisms (`unstraighten_swapTy_hom`), and the same identities and composites, which over the
identity of `ctx₀` are those of `A ⟨⟩`. -/
theorem unstraighten_swapTy : ∫⁻ (swapTy A) = ∫ A := by
  refine Displayed.ext_heq rfl (heq_of_eq (unstraighten_swapTy_hom A)) ?_ ?_
  · refine Function.hfunext rfl fun a a' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun x x' h => ?_
    obtain rfl := eq_of_heq h
    cases a
    exact HEq.rfl
  · refine Function.hfunext rfl fun a a' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun b b' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun c c' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun f f' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun g g' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun x x' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun y y' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun z z' h => ?_
    obtain rfl := eq_of_heq h
    cases a; cases b; cases c
    obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
    obtain rfl : g = 𝟙 _ := discrete'_hom_ext _ _
    refine Function.hfunext rfl fun φ φ' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun ψ ψ' h => ?_
    obtain rfl := eq_of_heq h
    exact HEq.rfl

/-- **The comprehensions agree on the types in the empty context**: the comprehension of the
contravariant model at `swapTy A` is that of the category model at `A`, both the projection of the
total category of the same displayed category (`unstraighten_swapTy`). -/
theorem compr_swapTy : CatOpModel.compr.obj (swapTy A) = CatModel.compr.obj A :=
  congrArg DisplayedCat.total.obj (unstraighten_swapTy A)

/-- **`χ_+` and `χ_-` agree on the types in the empty context**: across the equality of types
`ty_ctx₀_eq`, the comprehension of the contravariant model at `A` is that of the category model,
since `A` is `swapTy A` there (`swapTy_heq`). -/
theorem compr_cast_ty_ctx₀ :
    CatOpModel.compr.obj (cast ty_ctx₀_eq.symm A) = CatModel.compr.obj A :=
  (congrArg CatOpModel.compr.obj
    (eq_of_heq ((cast_heq _ A).trans (swapTy_heq A).symm))).trans (compr_swapTy A)

end Compr

end ComprehensionCategory.OverCat
