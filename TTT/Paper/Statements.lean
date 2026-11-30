import ComprehensionCategory.Readme
import DoubleDisplayed.Readme
import Displayed.Readme
import Paper.HomContexts

/-!
# Directed type theory, with a twist: bundled statements

The statements of the paper *Directed type theory, with a twist* (Chu, North) that the
formalization splits into several declarations, each bundled into one declaration named after its
number in the paper, so that `Paper/Readme.lean` restates every numbered definition and
result with a single `recall`. A bundle of propositions is a conjunction `∧`, a bundle of data a
product `×`, and a bundle of both a `×'` (`PProd`). Its components are the declarations of the
library, in the order of the paper's statement.

The statements that are a single declaration of the library are recalled directly in the Readme.

This file imports the whole library, including `OverCat/Shared/OpDisc`, whose rule op-Disc rests
on the axiom `emptyUnique`: it is needed to state Twist-Disc (Proposition 35).
-/

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

namespace Paper

open CategoryTheory Displayed ComprehensionCategory OverCat CatModel DiscreteModel
  Opfibration.Straightening Displayed.Discrete.Straightening

open scoped Displayed Displayed.Opfibration.Straightening

/-! ## Section 2: category models of MLTT -/

/-- **Definition 2** (Comprehension categories): over a category `C` with a terminal object `one`, a
comprehension category is a fibration `p : 𝒯 → C`, here a cloven fibration `D` displayed over `C`,
with a comprehension `χ : 𝒯 → C^→` over `C` preserving cartesian morphisms (`Comprehension D`). It
is full if `χ` is fully faithful (`FullComprehension D`), and split if `p` is (`SplitComprehension
D`). The comprehensions of the library do not use the terminal object, which only interprets the
empty context. -/
def definition2 :
    ({C : Type u} → [Category.{v} C] → (one : C) → Limits.IsTerminal one →
      (D : Displayed.{v₂, u₂} C) → [Fib D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (one : C) → Limits.IsTerminal one →
      (D : Displayed.{v₂, u₂} C) → [Fib D] → [Comprehension D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (one : C) → Limits.IsTerminal one →
      (D : Displayed.{v₂, u₂} C) → Type _) :=
  ⟨fun _ _ D _ => Comprehension D, fun _ _ D _ _ => FullComprehension D,
    fun _ _ D => SplitComprehension D⟩

/-- **Definition 3** (Non-split comprehension categories over `Cat`): the categories `DiscOpfib`,
`SplitOpfib`, `SplitFib` and `Cat^→` of discrete opfibrations, split opfibrations, split fibrations
and arbitrary functors, fibred over `Cat` by pullback, with the forgetful functors into `Cat^→` as
comprehensions: the discrete opfibration, split opfibration, split fibration and functor
pseudo-models. Here they are `DiscOpfibCat`, `SplitOpfibLax`, `SplitFibLax` and `DisplayedCat`, of
displayed categories, the last equivalent to `cod Cat`, that is `Cat^→` (`DisplayedCat.codEquiv`),
with the total categories as comprehension. Their reindexing is strictly functorial, so they are
also split. -/
def definition3 :
    FullComprehension DiscOpfibCat.{u, u, u, u} × FullComprehension SplitOpfibLax.{u, u, u, u} ×
      FullComprehension SplitFibLax.{u, u, u, u} × FullComprehension DisplayedCat.{u, u, u, u} :=
  ⟨FibredModel.discOpfibFullComprehension, FibredModel.splitOpfibFullComprehension,
    FibredModel.splitFibFullComprehension, FibredModel.displayedCatFullComprehension⟩

/-- **Definition 4** (`𝒯_s, 𝒯_+, 𝒯_-, 𝒯_d`): the contravariant Grothendieck constructions of `A ↦
[A, DiscCat]`, `[A, Cat]_lax`, `[Aᵒᵖ, Cat]_oplax` and `LaxNormal[Aᵒᵖ, Prof]_lax,repr`, split
fibrations over `Cat` with their projections `p_k : 𝒯_k → Cat`. Here they are displayed over `Cat`:
`IDisc`, the functors into discrete categories; `ICatLax`, with the lax transformations `LaxTrans`;
`ICatOpLax`, the functors `Op' A ⥤ Cat`, with the oplax transformations `OplaxTrans`; and `IProf`,
the lax normal functors into Mathlib's `ProfCat`, with the transformations with representable
components `ReprHom`. -/
def definition4 :
    SplitFib IDisc.{v₂, u₂, v₁, u₁} × SplitFib ICatLax.{v₂, u₂, v₁, u₁} ×
      SplitFib ICatOpLax.{v₂, u₂, v₁, u₁} ×
      SplitFib IProf.{u₂, v₁, u₁} :=
  ⟨IDisc.splitFib, ICatLax.splitFib, ICatOpLax.splitFib,
    IProf.splitFib⟩

/-- **Proposition 5** (Straightening-unstraightening): the functors `(⊳ˢ)* : 𝒯_s → DiscOpfib`,
`(⊳⁺)* : 𝒯_+ → SplitOpfib`, `(⊳⁻)* : 𝒯_- → SplitFib` and `(⊳ᵈ)* : 𝒯_d → Cat^→`, sending `(A, B)` to
the projection `A ⊳ B → A` of the Grothendieck construction, induce fibred equivalences over `Cat`:
equivalences over `Cat` whose functors and inverses preserve cartesian morphisms, as those of every
equivalence over `Cat` do (`VertEquivalence.fibred`). -/
def proposition5 :
    FibredEquivalence IDisc.{v₂, u₂, v₁, u₁} DiscOpfibCat.{v₂, u₂, v₁, u₁} ×
      FibredEquivalence ICatLax.{v₂, u₂, v₁, u₁} SplitOpfibLax.{v₂, u₂, v₁, u₁} ×
      FibredEquivalence ICatOpLax.{v₂, u₂, v₁, u₁} SplitFibLax.{v₂, u₂, v₁, u₁} ×
      FibredEquivalence IProf.{u₂, v₁, u₁} DisplayedCat.{u₂, u₂, v₁, u₁} :=
  ⟨Discrete.Straightening.straighteningEquiv.fibred,
    Opfibration.Straightening.straighteningEquivLax.fibred,
    Fibration.Straightening.straighteningEquivLax.fibred, Straightening.straighteningEquiv.fibred⟩

/-- **Definition 6** (Split comprehension categories over `Cat`): the discrete, covariant,
contravariant and displayed category models, the full split comprehension categories `(p_k, χ_k)`
over `Cat` for `k = s, +, -, d`, where `χ_k : 𝒯_k → Cat^→` is `(⊳ᵏ)*` followed by the forgetful
functor into `Cat^→`. Here `χ_k` is `compr`, defined as this composite, the unstraightening followed
by forgetting the cleavage and taking total categories (`CatModel.compr`, …). -/
def definition6 :
    FullSplitComprehension IDisc.{u, u, u, u} × FullSplitComprehension ICatLax.{u, u, u, u} ×
      FullSplitComprehension ICatOpLax.{u, u, u, u} × FullSplitComprehension IProf.{u, u, u} :=
  ⟨DiscreteModel.fullSplitComprehension, CatModel.fullSplitComprehension,
    CatOpModel.fullSplitComprehension, DisplayedModel.fullSplitComprehension⟩

/-- **Remark 7**, its last sentence: `DispCat(A)` is, up to isomorphism, the category of
displayed categories over `A`: straightening and unstraightening are inverse vertical functors. -/
theorem remark7 :
    Straightening.straighten ⋙ᵥ Straightening.unstraighten =
        VertFunctor.id DisplayedCat.{u, u, v₁, u₁} ∧
      Straightening.unstraighten ⋙ᵥ Straightening.straighten =
        VertFunctor.id IProf.{u, v₁, u₁} :=
  ⟨Straightening.straighten_comp_unstraighten, Straightening.unstraighten_comp_straighten⟩

/-- **Definition 8**: for `k = s, +, -, d`, the presheaves `Ty_k` and `Tm_k` of types and terms of
the CwF on `Cat` of the discrete, covariant, contravariant and displayed category models: `Ty_k(Γ)`
is the set of objects of the fibre `(𝒯_k)_Γ`, and `Tm_k(Γ, A)` the set of sections of `χ_k(A)`
(`Displayed.toCwF_ty_obj`, `Displayed.toCwF_tm_obj`). -/
def definition8 :
    CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} ×
      CwF.{u + 1, u} Cat.{u, u} :=
  ⟨IDisc.{u, u, u, u}.toCwF, ICatLax.{u, u, u, u}.toCwF,
    ICatOpLax.{u, u, u, u}.toCwF, IProf.{u, u, u}.toCwF⟩

/-- **Proposition 10** (Soundness): together, the four full split comprehension categories of
Definition 6 model the rules of TTT₀, four copies of MLTT that share their contexts. Their common
category of contexts is `Cat`, in which the empty context `⋄`, the category `ctx₀` with one object,
is terminal (Ctx-Emp), and each is a CwF (Definition 8), whose context extension, variable `Tm.var`
and substitution interpret Ctx-Ext, Var, and Weak and Subst, the substitutions along the projections
and along the sections of terms. The interpretation of the syntax itself is not formalized. -/
def proposition10 :
    Limits.IsTerminal ctx₀.{u} ×
      (CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} ×
        CwF.{u + 1, u} Cat.{u, u}) :=
  ⟨isTerminalDiscrete'PUnit, definition8⟩

/-- **Proposition 13**: strict comprehension category morphisms from the discrete category model to
the covariant category model, and from the covariant and contravariant category models to the
displayed category model. Additionally, for the terminal category `ctx₀`, `Ty_+(ctx₀) = Ty_-(ctx₀)`
(`ty_ctx₀_eq`), and `χ_+` and `χ_-` agree on these types (`compr_swapTy`), across the bijection
`swapTyEquiv`, which computes and is the identity across the equality (`swapTy_heq`). In particular,
the rules relating the kinds of types: Lift-Intro and Lift-Elim (along a strict map over the
identity, the terms of `A` are those of its image), Lift-Ext (the context extensions are the same),
◇-Swap-Ty and ◇-Swap-Tm (`swapTmEquiv`). -/
def proposition13 :
    StrictComprehensionMap (𝟭 Cat.{u, u}) IDisc.{u, u, u, u} ICatLax.{u, u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) ICatLax.{u, u, u, u} IProf.{u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) ICatOpLax.{u, u, u, u}
        IProf.{u, u, u} ×'
      (ICatOpLax.{u, u, u, u}.Ty ctx₀ = ICatLax.{u, u, u, u}.Ty ctx₀) ×'
      (ICatLax.{u, u}.Ty ctx₀ ≃ ICatOpLax.{u, u}.Ty ctx₀) ×'
      (∀ A : ICatLax.{u, u}.Ty ctx₀.{u}, swapTy A ≍ A) ×'
      (∀ A : ICatLax.{u, u}.Ty ctx₀.{u}, CatOpModel.compr.obj (swapTy A) = CatModel.compr.obj A) ×'
      (∀ A : ICatLax.{u, u}.Ty ctx₀, Tm(ctx₀, A) ≃ Tm(ctx₀, swapTy A)) ×'
      (∀ {C : Type u₁} [Category.{v₁} C] {D : Displayed.{v₃, u₃} C} [Fib D] [Comprehension D]
        {E : Displayed.{v₄, u₄} C} [Fib E] [Comprehension E]
        (M : StrictComprehensionMap (𝟭 C) D E) {Γ : C} {A : D.Ty Γ},
        Tm(Γ, A) ≃ Tm(Γ, M.toPre.obj A)) ×'
      (∀ {C : Type u₁} [Category.{v₁} C] {D : Displayed.{v₃, u₃} C} [Fib D] [Comprehension D]
        {E : Displayed.{v₄, u₄} C} [Fib E] [Comprehension E]
        (M : StrictComprehensionMap (𝟭 C) D E) {Γ : C} (A : D.Ty Γ),
        Γ ▹ M.toPre.obj A = Γ ▹ A) :=
  ⟨forgetComprehensionMap, catToDispComprehensionMap, catOpToDispComprehensionMap,
    ty_ctx₀_eq, swapTyEquiv, swapTy_heq, compr_swapTy, swapTmEquiv, fun M => M.tmEquiv,
    by intros; rfl⟩

/-- **Proposition 14** (Universes): the covariant category model supports Coquand universes `U_s`,
`U_+` and `U_-` classifying the discrete, covariant and contravariant types of a lower level, `El_k
: Tm_+(Γ, U_k) ≅ Ty_k(Γ) : Code_k`. `U_-` is the opposite of `U_+` (`Uop_eq_op`). -/
def proposition14 :
    HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} SmallIDisc.{v} ×'
      HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} CatModel.SmallICat.{v} ×'
      HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} CatOpModel.SmallICatOp.{v} ×'
      (∀ Γ : Cat.{v + 1, v + 1}, Uop Γ = CatModel.op (CatModel.U Γ)) :=
  ⟨hasUniverseDisc, CatModel.hasUniverse, hasUniverseOp, Uop_eq_op⟩

/-- **Proposition 16** (Σ-types): the discrete, covariant, contravariant and displayed category
models have strictly stable Σ-types, and the strict comprehension category inclusions strictly
preserve them (Lift-Σ). -/
def proposition16 :
    HasSigma IDisc.{u, u, u, u} ×' HasSigma ICatLax.{u, u, u, u} ×'
      HasSigma ICatOpLax.{u, u, u, u} ×'
      HasSigma IProf.{u, u, u} ×'
      (forgetComprehensionMap.{u}.PreservesSigma ∧ catToDispComprehensionMap.{u}.PreservesSigma ∧
        catOpToDispComprehensionMap.{u}.PreservesSigma) :=
  ⟨DiscreteModel.hasSigma, CatModel.hasSigma, CatOpModel.hasSigma, DisplayedModel.hasSigma,
    forgetComprehensionMap_preservesSigma, catToDispComprehensionMap_preservesSigma,
    catOpToDispComprehensionMap_preservesSigma⟩

/-- **Proposition 20** (Opposite types): for `k ∈ {s, +, -}`, the category model of TTT₀ validates
the rules for opposite types: op-Form (`DiscreteModel.op`, `CatModel.op`, `CatOpModel.op`), stable
under substitution, op-Inv, op-Disc and Lift-op. -/
theorem proposition20 :
    (∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ), DiscreteModel.op (DiscreteModel.op A) = A) ∧
      (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ), CatModel.op (CatModel.op A) = A) ∧
      (∀ {Γ : Cat.{u, u}} (A : ICatOpLax.{u, u}.Ty Γ),
        CatOpModel.op (CatOpModel.op A) = A) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : IDisc.{u, u}.Ty Γ),
        (DiscreteModel.op A)⦃σ⦄ = DiscreteModel.op A⦃σ⦄) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : ICatLax.{u, u}.Ty Γ),
        (CatModel.op A)⦃σ⦄ = CatModel.op A⦃σ⦄) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : ICatOpLax.{u, u}.Ty Γ),
        (CatOpModel.op A)⦃σ⦄ = CatOpModel.op A⦃σ⦄) ∧
      (∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ), DiscreteModel.op A = A) ∧
      (∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ),
        forgetComprehensionMap.toPre.obj (DiscreteModel.op A) =
          CatModel.op (forgetComprehensionMap.toPre.obj A)) :=
  ⟨DiscreteModel.op_op, CatModel.op_op, CatOpModel.op_op, DiscreteModel.pull_op,
    CatModel.pull_op, CatOpModel.pull_op, DiscreteModel.op_eq_self,
    forgetComprehensionMap_obj_op⟩

/-- **Proposition 22** (Hom-types): for `k ∈ {s, +}`, the category model of TTT₀ validates the rules
for Hom-types: Hom-Form (`homAt`, a discrete type stable under substitution, and `homDiscAt` for
discrete types), Lift-Hom and Hom-Disc. -/
theorem proposition22 :
    (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a : Tm(Γ, CatModel.op A))
        (b : Tm(Γ, A)), (homAt a b)⦃σ⦄ = homAt (A := A⦃σ⦄) a⦃σ⦄ b⦃σ⦄) ∧
      (∀ {Γ : Cat.{u, u}} {A : IDisc.{u, u}.Ty Γ} (a : Tm(Γ, DiscreteModel.op A)) (b : Tm(Γ, A)),
        homDiscAt a b = homAt (A := forgetComprehensionMap.toPre.obj A)
          (forgetComprehensionMap.tmEquiv a) (forgetComprehensionMap.tmEquiv b)) ∧
      (∀ {Γ : Cat.{u, u}} {A : IDisc.{u, u}.Ty Γ} (a b : Tm(Γ, A)),
        Tm(Γ, homDiscAt (OverCat.Tm.toOp a) b) → a = b) :=
  ⟨pull_homAt, homDiscAt_eq, eq_of_homDiscAt⟩

/-! ## Section 3: dependent 2-sided fibrations and twisted types -/

/-- **Remark 30**: D2SFibs are the fibrations in the 2-category of split opfibrations over `A`. A
split fibration in a 2-category with comma objects is an algebra of the 2-monad `R'` of the dual
comma AWFS, through the comma objects `B/f`; in `Cat` these are the split fibrations. The split
opfibrations over `A` form a 2-category `SplitOpfibStr₂ A` with comma objects, and for `C` doubly
displayed over `B` with given pushforwards, the split D2SFib structures on `C` are the `R'`-algebra
structures on the projection `q : C.total ⟶ B` in it. -/
def remark30 :
    (∀ {E : Cat.{u, u}} (D : Displayed.{u, u} E), SplitFib D ≃ Fibration.RAlgStr E D) ×'
      (∀ (A : Type u₁) [Category.{v₁} A], TwoCategory.HasCommas (SplitOpfibStr₂.{u} A)) ×'
      (∀ {A : Type u₁} [Category.{v₁} A] {B : SplitOpfibStr₂.{u} A}
        (C : DoubleDisplayed.{u, u} B.D) [p : DoubleDisplayed.SplitD2SPush C],
        {s : DoubleDisplayed.SplitD2SFib C //
            @DoubleDisplayed.SplitD2SFib.toSplitD2SPush _ _ _ _ C s = p} ≃
          DoubleDisplayed.D2SFib.RAlgStr₂ C) :=
  ⟨Fibration.splitFibEquiv, fun _ _ => SplitOpfibStr₂.hasCommas,
    fun C _ => DoubleDisplayed.D2SFib.splitD2SFibEquivRAlg C⟩

/-- **Lemma 32**: given a D2SFib `q : C → A ⊳ B` and a morphism `(F, G) : (A', B') → (A, B)` of
`ICat`, the pullback of `q` along `(⊳⁺)*(F, G)` is a D2SFib from `A'` to `B'`, and this induces a
fibred category `D2SFib`. Here along any opcartesian functor between split opfibrations, and
`D2SFibStr` is split over `SplitOpfibStr`. -/
def lemma32 :
    (∀ {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A} [SplitOpfib B]
        {A' : Type u₄} [Category.{v₄} A'] {B' : Displayed.{v₅, u₅} A'} [SplitOpfib B']
        {F : A ⥤ A'} (H : OpcartesianFunctor F B B') (C' : DoubleDisplayed.{v₆, u₆} B')
        [DoubleDisplayed.SplitD2SFib C'],
        DoubleDisplayed.SplitD2SFib (C'.reindex H.toDispFunctor)) ×
      DoubleDisplayed.SplitDDFib DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  ⟨fun H C' => DoubleDisplayed.reindexSplitD2SFib H C', DoubleDisplayed.D2SFibStr.splitDDFib⟩

/-- **Proposition 33** (Straightening-unstraightening for D2SFibs): unstraightening of dependent
profunctors extends to a fibred equivalence `Φ : DProf ≃ D2SFib` over `ICat`. Here between dependent
profunctors over `ICatStr` and split D2SFibs over `SplitOpfibStr`, over the equivalence `ICatStr ≃
SplitOpfibStr`, and, as in the paper, between dependent profunctors and D2SFibs both fibred over
`ICatStr` (`D2SFibICat`, the reindexing of `D2SFibStr`), over its identity; both split fibrations
over their bases. -/
def proposition33 :
    DoubleDisplayed.EquivalenceOver
        Opfibration.Straightening.straighteningEquivStr.{v₂, u₂, v₁, u₁}
        DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
        DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} ×
      DoubleDisplayed.EquivalenceOver
        (Displayed.VertEquivalence.refl ICatStr.{v₂, u₂, v₁, u₁})
        DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
        DoubleDisplayed.D2SFib.Straightening.D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁} ×
      DoubleDisplayed.SplitDDFib DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁} ×
      DoubleDisplayed.SplitDDFib DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  ⟨DoubleDisplayed.D2SFib.Straightening.straighteningEquiv,
    DoubleDisplayed.D2SFib.Straightening.straighteningEquivICat, DoubleDisplayed.DProf.splitDDFib,
    DoubleDisplayed.D2SFibStr.splitDDFib⟩

/-- **Remark 34**: a span `A ← C → B` is a 2-sided fibration in Street's sense exactly when `C → A ×
B ≅ A ⊳ const_B` is a D2SFib, and Street's equivalence `Prof ≃ 2SFib` commutes with `DProf ≃
D2SFib`. Here split two-sided fibrations over `A × B` are the split D2SFibs over the constant family
`∫ (constCat A B)`; profunctors `A × Bᵒᵖ ⥤ Cat` are the dependent profunctors over `constCat A B`;
Street's equivalence `Prof(A, B) ≃ 2SFib(A, B)`, whose functor is the two-sided Grothendieck
construction, commutes with the straightening of D2SFibs over `constCat A B`, through these
inclusions; and, fibred over `Cat × Cat`, Street's equivalence `Prof ≃ 2SFib` commutes with the
inclusions into `DProf` and `D2SFib`, over the inclusion of `Cat × Cat` into `ICat`. -/
def remark34 :
    (∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
        (E : Displayed.{v₃, u₃} (A × B)),
        DoubleDisplayed.SplitTwoSidedFib E ≃
          DoubleDisplayed.SplitD2SFib (DoubleDisplayed.ofProd E)) ×'
      (∀ (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B],
        Cat.of (∫ (DoubleDisplayed.constCat A B ⋙ opFunctor')).Total ≅ Cat.of (A × Bᵒᵖ)) ×'
      (∀ (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B],
        (A × Bᵒᵖ ⥤ Cat.{v₃, u₃}) ≌ DoubleDisplayed.TwoSidedFibCat.{v₃, u₃} A B) ×'
      (∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
        (P : A × Bᵒᵖ ⥤ Cat.{v₃, u₃}),
        ((DoubleDisplayed.streetEquiv A B).functor.obj P).E =
          DoubleDisplayed.twoSidedUnstraightening P) ×'
      (∀ (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B],
        (DoubleDisplayed.streetEquiv.{v₃, u₃} A B).functor ⋙
            (DoubleDisplayed.twoSidedEquiv A B).functor =
          (DoubleDisplayed.profEquiv A B).functor ⋙
            (DoubleDisplayed.D2SFib.Straightening.fiberEquiv
              (DoubleDisplayed.constCat A B)).functor) ×'
      Displayed.VertEquivalence DoubleDisplayed.Prof.{v₃, u₃, v₂, u₂, v₁, u₁}
        DoubleDisplayed.TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} ×'
      DispFunctor.comp DoubleDisplayed.streetFunctor.{v₃, u₃, v₂, u₂, v₁, u₁}
          DoubleDisplayed.twoSidedIncl.{v₃, u₃, v₂, u₂, v₁, u₁} =
        DispFunctor.comp DoubleDisplayed.profIncl.{v₃, u₃, v₂, u₂, v₁, u₁}
          (DoubleDisplayed.DDFunctor.overTotal
            DoubleDisplayed.D2SFib.Straightening.unstraightenICat.{v₃, u₃, v₂, u₂, v₁, u₁}) :=
  ⟨DoubleDisplayed.splitD2SFibEquiv, DoubleDisplayed.prodOpIso, DoubleDisplayed.streetEquiv,
    fun P => DoubleDisplayed.streetEquiv_functor_obj _ _ P, DoubleDisplayed.streetEquiv_square,
    DoubleDisplayed.streetEquivFibred, DoubleDisplayed.streetFunctor_comp_twoSidedIncl⟩

/-- **Proposition 35** (Twisted types): the category model of TTT₀ validates the rules for twisted
types: Twist (`twist`, a type of the displayed model in context `Γ ▹ B` for a type in context `Γ ▹
Bᵒᵖ`, stable under substitution), Twist-Weak and Twist-Disc, the latter through the rule op-Disc. -/
theorem proposition35 :
    (∀ {Γ : Cat.{u, u}} (B C : ICatLax.{u, u}.Ty Γ), twist (C⦃𝐩 (Bᵒᵖ)⦄) = (catToDisp C)⦃𝐩 B⦄) ∧
      (∀ {Γ : Cat.{u, u}} (B : IDisc.{u, u}.Ty Γ) (C : ICatLax.{u, u}.Ty (Γ ▹ DiscreteModel.op B)),
        twist (B := B.toFunctor) C = catToDisp C) ∧
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {B : ICatLax.{u, u}.Ty Γ}
        (C : ICatLax.{u, u}.Ty (Γ ▹ Bᵒᵖ)), (twist C)⦃𝐪(σ, B)⦄ = twist (C⦃𝐪(σ, Bᵒᵖ)⦄)) :=
  ⟨twist_weak, twist_disc, pull_twist⟩

/-- **Proposition 37**: for a covariant type `Γ ⊢ A`, `⟦Γ ▹ b : A ▹ a : A ▸ f : Hom_A(ā, b)⟧ ≅ ⟦Γ⟧ ⊳
⟦A⟧^→`, the extension by the arrow categories of the values of `A` (`arrowTy A`), and under this
isomorphism the projection onto `⟦Γ ▹ b : A ▹ a : A⟧` is fibrewise `⟨cod, dom⟩`. -/
def proposition37 :
    (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
        ((Γ ▹ A ▹ A⦃𝐩 A⦄) ▹ twist (homFunctor A) : Cat.{u, u}) ≅ Γ ▹ arrowTy A) ×'
      (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
        (twistHomIso A).hom ≫ codDom A = 𝐩 (twist (homFunctor A))) :=
  ⟨twistHomIso, twistHomIso_hom_codDom⟩

/-! ## Section 4: Twisted Type Theory -/

/-- **Proposition 39** (Hom-Intro): the category model of TTT₀ validates Hom-Intro, `Γ ⊢ Refl_a₀ :ᵈ
Hom_A(ā₀, a₀)` (`reflAt`), stable under substitution. -/
def proposition39 :
    (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        Tm(Γ, ((twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄)⦃a₀.sec⦄)) ×'
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        (reflAt a₀)⦃σ⦄ = reflAt a₀⦃σ⦄) :=
  ⟨reflAt, reflAt_pull⟩

/-- **Proposition 40** (Hom-Elim): the category model of TTT₀ validates Hom-Elim and Hom-Comp: for
the motive `D` in context `Γ ▹ b : A ▹ᵈ f : Hom_A(ā₀, b)` (`homElimCtx`) and `d` a term of `D[a₀/b,
Refl_a₀/f]` (along `homElimR`), the term `j(f, d)` (`homElim`), with `j(Refl_a₀, d) ≡ d`
(`homComp`), stable under substitution. -/
def proposition40 :
    (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        homElimCtx a₀ = (Γ ▹ A ▹ (twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄ : Cat.{u, u})) ×'
      (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        homElimR a₀ = consSec a₀.sec (reflAt a₀)) ×'
      (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} {a₀ : Tm(Γ, A)}
        (D : ICatLax.{u, u}.Ty (homElimCtx a₀)), Tm(Γ, D⦃homElimR a₀⦄) → Tm(homElimCtx a₀, D)) ×'
      (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} {a₀ : Tm(Γ, A)}
        (D : ICatLax.{u, u}.Ty (homElimCtx a₀)) (d : Tm(Γ, D⦃homElimR a₀⦄)),
        (homElim D d)⦃homElimR a₀⦄ = d) ×'
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} {a₀ : Tm(Γ, A)}
        (D : ICatLax.{u, u}.Ty (homElimCtx a₀)) (d : Tm(Γ, D⦃homElimR a₀⦄)),
        (homElim D d)⦃homElimCtxMap σ a₀⦄ = homElim (D⦃homElimCtxMap σ a₀⦄) d⦃σ⦄) :=
  ⟨fun _ => rfl, fun _ => rfl, homElim, homComp, homElim_pull⟩

/-- **Proposition 41**: for covariant types `Γ ⊢ A` and `Γ ⊢ B`, a natural isomorphism `app :
Tm_d(Γ, Ā → B) ≅ Tm(Γ ▹ a : A, B) : λ` (`funTwistEquiv`, natural by `funTwistEquiv_pull`). Here `Ā →
B` (`funTwist`) is the twist of the function type in context `Γ ▹ X : U ▹ Y : Uᵒᵖ`, substituted by
the codes of `B` and `A`, and is stable under substitution. -/
def proposition41 :
    (∀ {Γ : Cat.{v + 1, v + 1}} (A B : Γ ⥤ Cat.{v, v}),
        funTwist A B =
          (twist (B := CatModel.U (funCtx₀ Γ)) (Π[funDom Γ] (funCod Γ)⦃𝐩 (funDom Γ)⦄))⦃consSec
            (CatModel.code B).sec (CatModel.code A)⦄) ×'
      (∀ {Γ : Cat.{v + 1, v + 1}} (A B : Γ ⥤ Cat.{v, v}),
        Tm(Γ, funTwist A B) ≃ Tm(Γ ▹ CatModel.lift A, (CatModel.lift B)⦃𝐩 (CatModel.lift A)⦄)) ×'
      (∀ {Γ Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) (A B : Γ ⥤ Cat.{v, v}),
        (funTwist A B)⦃σ⦄ = funTwist (σ.toFunctor ⋙ A) (σ.toFunctor ⋙ B)) ×'
      (∀ {Γ Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) {A B : Γ ⥤ Cat.{v, v}} (t : Tm(Γ, funTwist A B)),
        funTwistEquiv (σ.toFunctor ⋙ A) (σ.toFunctor ⋙ B) (t⦃σ⦄.castTy (funTwist_pull σ A B)) =
          (funTwistEquiv A B t)⦃𝐪(σ, CatModel.lift A)⦄) :=
  ⟨fun _ _ => rfl, funTwistEquiv, funTwist_pull, funTwistEquiv_pull⟩

/-- **Proposition 42**: for covariant types `Γ ⊢ A` and `Γ ▹ a : A ⊢ B`, a natural isomorphism
`⟨fst, snd⟩ : Tm(Γ, (Σ_{a:A} B)ᵒᵖ) ≅ Σ_{x : Tm(Γ, Aᵒᵖ)} Tm_d(Γ, Bᵒᵖ[x̄/a]) : pair` (`opSigmaEquiv`),
from the isomorphism of categories `⟦Γ ▹ a : Aᵒᵖ ▸ b : Bᵒᵖ[ā/a]⟧ ≅ ⟦Γ⟧ ⊳ ⟦(Σ_{a:A} B)ᵒᵖ⟧`
(`opSigmaIso`), with `fst` and `snd` stable under substitution. -/
def proposition42 :
    (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ) (B : ICatLax.{u, u}.Ty (Γ ▹ A)),
        Tm(Γ, (Σ[A] B)ᵒᵖ) ≃ Σ x : Tm(Γ, Aᵒᵖ), Tm(Γ, (twist (B := Aᵒᵖ) (Bᵒᵖ))⦃x.sec⦄)) ×'
      (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ) (B : ICatLax.{u, u}.Ty (Γ ▹ A)),
        (Γ ▹ Aᵒᵖ ▹ twist (B := Aᵒᵖ) (Bᵒᵖ) : Cat.{u, u}) ≅ Γ ▹ (Σ[A] B)ᵒᵖ) ×'
      (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} {B : ICatLax.{u, u}.Ty (Γ ▹ A)}
        {Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) (t : Tm(Γ, (Σ[A] B)ᵒᵖ)),
        opFst (A := A⦃σ⦄) (B := B⦃𝐪(σ, A)⦄) t⦃σ⦄ = (opFst t)⦃σ⦄) ×'
      (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} {B : ICatLax.{u, u}.Ty (Γ ▹ A)}
        {Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) (t : Tm(Γ, (Σ[A] B)ᵒᵖ)),
        (opSnd (A := A⦃σ⦄) (B := B⦃𝐪(σ, A)⦄) t⦃σ⦄).sec ≍ ((opSnd t)⦃σ⦄).sec) :=
  ⟨opSigmaEquiv, opSigmaIso, opFst_pull, opSnd_pull⟩

/-- **Corollary 44** (Soundness of TTT): the category model of TTT₀ validates all the rules of TTT
(Definition 43), each by the proposition that validates it: the Lift and ◇-Swap rules (Proposition
13), universes (14), Σ-types with Lift-Σ (16), Π-types (19), opposite types with Lift-op (20),
Hom-types with Lift-Hom (22), twisted types (35), Hom-Intro (39), Hom-Elim and Hom-Comp (40),
twisted function types (41) and opposites of Σ-types (42). The contexts are the categories `Cat.{v +
1, v + 1}`, where the universes of the types of level `v` are. -/
def corollary44 :
    type_of% @proposition13.{v + 1, v₁, u₁, v₃, u₃, v₄, u₄} ×' type_of% @proposition14.{v} ×'
      type_of% @proposition16.{v + 1} ×' type_of% @ComprehensionCategory.OverCat.hasPi.{v + 1} ×'
      type_of% @proposition20.{v + 1} ×' type_of% @proposition22.{v + 1} ×'
      type_of% @proposition35.{v + 1} ×' type_of% @proposition39.{v + 1} ×'
      type_of% @proposition40.{v + 1} ×' type_of% @proposition41.{v} ×'
      type_of% @proposition42.{v + 1} :=
  ⟨proposition13, proposition14, proposition16, ComprehensionCategory.OverCat.hasPi, proposition20,
    proposition22, proposition35, proposition39, proposition40, proposition41, proposition42⟩

/-! ## Section 5: applications -/

/-- **Proposition 45**: for a contravariant type `Γ ⊢ A` and a discrete type `Γ ⊢ B`, a natural
bijection `Tm_s(Γ, Hom_U(A, B)) ≅ Tm(Γ, A → B)`, and for a covariant `A`, `Tm_d(Γ, Hom_U(Ā, B)) ≅
Tm_d(Γ, Ā → B)`: directed univalence. Here from the function types to the Hom-types (`dunivTmEquiv`,
`twistedDunivEquiv`), naturally in `Γ`. -/
def proposition45 :
    (∀ {Γ : Cat.{v + 1, v + 1}} (A : Op' Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ),
        Tm(Γ, funU A B) ≃ Tm(Γ, homU A B)) ×'
      (∀ {Γ : Cat.{v + 1, v + 1}} {A : Op' Γ ⥤ Cat.{v, v}} {B : IDiscOb.{v, v} Γ}
        {Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) (t : Tm(Γ, funU A B)),
        (dunivTmEquiv A B t)⦃σ⦄.castTy (homU_pull A B σ) =
          dunivTmEquiv (ICatOpLax.reindex σ.toFunctor A) (SmallIDisc.pull σ B)
            (t⦃σ⦄.castTy (funU_pull A B σ))) ×'
      (∀ {Γ : Cat.{v + 1, v + 1}} (A : Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ),
        Tm(Γ, funTwist A B.toFunctor) ≃ Tm(Γ, twistedHomU A B)) ×'
      (∀ {Γ Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) {A : Γ ⥤ Cat.{v, v}} {B : IDiscOb.{v, v} Γ}
        (t : Tm(Γ, funTwist A B.toFunctor)),
        (twistedDunivEquiv A B t)⦃σ⦄.castTy (twistedHomU_pull σ A B) =
          twistedDunivEquiv (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B)
            (t⦃σ⦄.castTy (funTwist_pull σ A B.toFunctor))) :=
  ⟨dunivTmEquiv, dunivTmEquiv_pull, twistedDunivEquiv, twistedDunivEquiv_pull⟩

/-! ## Appendix A: straightening and unstraightening for D2SFibs -/

section Appendix

open DoubleDisplayed.D2SFib.Straightening in
/-- **Proposition 55**: straightening and unstraightening induce an equivalence of categories `Φ :
[A ⊳ Bᵒᵖ, Cat] ≃ D2SFib(A, B) : Ψ`: the unit `P ≅ Ψ(Φ(P))`, by identity functors, and the counit
`Φ(Ψ(E)) ⟶ E` with its inverse `ε`, maps of D2SFibs inverse to each other. -/
def proposition55 :
    (∀ {A : Type u₁} [Category.{v₁} A] {F : A ⥤ Cat.{v₂, u₂}}
        (P : (∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}),
        P ≅ straightenObj (Unstraightening P)) ×'
      (∀ {A : Cat.{v₁, u₁}} {B : SplitOpfibOb.{v₂, u₂} A}
        (E : DoubleDisplayed.D2SFibCat.{v₃, u₃} B.toDisplayed),
        DoubleDisplayed.D2SFibMap (counitStrHom B) (Unstraightening (straightenDProf E)) E.C) ×'
      (∀ {A : Cat.{v₁, u₁}} {B : SplitOpfibOb.{v₂, u₂} A}
        (E : DoubleDisplayed.D2SFibCat.{v₃, u₃} B.toDisplayed),
        DoubleDisplayed.D2SFibMap (counitStrInv B) E.C (Unstraightening (straightenDProf E))) ×'
      (∀ {A : Cat.{v₁, u₁}} {B : SplitOpfibOb.{v₂, u₂} A}
        (E : DoubleDisplayed.D2SFibCat.{v₃, u₃} B.toDisplayed),
        (counitHom E).comp (counitInv E) ≍
          DoubleDisplayed.D2SFibMap.id (Unstraightening (straightenDProf E))) ×'
      (∀ {A : Cat.{v₁, u₁}} {B : SplitOpfibOb.{v₂, u₂} A}
        (E : DoubleDisplayed.D2SFibCat.{v₃, u₃} B.toDisplayed),
        (counitInv E).comp (counitHom E) ≍ DoubleDisplayed.D2SFibMap.id E.C) :=
  ⟨unitApp, counitHom, counitInv, counitHom_comp_counitInv, counitInv_comp_counitHom⟩

end Appendix

end Paper
