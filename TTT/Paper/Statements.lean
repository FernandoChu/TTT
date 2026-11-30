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
on the axiom `emptyUnique`: it is needed to state Twist-Disc (Proposition 34).
-/

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

namespace Paper

open CategoryTheory Displayed ComprehensionCategory OverCat CatModel DiscreteModel
  Opfibration.Straightening Displayed.Discrete.Straightening

open scoped Displayed Displayed.Opfibration.Straightening

/-! ## Section 2: category models of MLTT -/

/-- **Definition 2** (comprehension category): a comprehension structure on a cloven fibration
`D`, its fullness, and split comprehension categories. -/
def definition2 :
    ({C : Type u} → [Category.{v} C] → (D : Displayed.{v₂, u₂} C) → [Fib D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (D : Displayed.{v₂, u₂} C) → [Fib D] →
      [Comprehension D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (D : Displayed.{v₂, u₂} C) → Type _) :=
  ⟨@Comprehension, @FullComprehension, @SplitComprehension⟩

/-- **Definition 3** (non-split comprehension categories over `Cat`): the discrete opfibration,
split opfibration, split fibration and functor models, with the total categories as
comprehension. The last is `DisplayedCat`, which is `cod Cat` up to the equivalence
`DisplayedCat.codEquiv`. Here reindexing is strictly functorial, so they are also split. -/
def definition3 :
    FullComprehension DiscOpfibCat.{u, u, u, u} × FullComprehension SplitOpfibLax.{u, u, u, u} ×
      FullComprehension SplitFibLax.{u, u, u, u} × FullComprehension DisplayedCat.{u, u, u, u} :=
  ⟨FibredModel.discOpfibFullComprehension, FibredModel.splitOpfibFullComprehension,
    FibredModel.splitFibFullComprehension, FibredModel.displayedCatFullComprehension⟩

/-- **Definition 4** (split comprehension categories over `Cat`): the categories of indexed discrete
categories, of indexed categories with lax transformations, of contravariant indexed categories
with oplax transformations, and of lax normal functors from `Aᵒᵖ` into profunctors, split
fibrations over `Cat`. -/
def definition4 :
    SplitFib IDisc.{v₂, u₂, v₁, u₁} × SplitFib ICatLax.{v₂, u₂, v₁, u₁} ×
      SplitFib Fibration.Straightening.ICatOpLax.{v₂, u₂, v₁, u₁} ×
      SplitFib Straightening.IProf.{u₂, v₁, u₁} :=
  ⟨IDisc.splitFib, ICatLax.splitFib, Fibration.Straightening.ICatOpLax.splitFib,
    Straightening.splitFibIProf⟩

/-- **Proposition 5** (straightening–unstraightening): equivalences over `Cat` for discrete
opfibrations, split opfibrations, split fibrations and displayed categories, whose
unstraightenings preserve the chosen cartesian lifts, so that they are fibred. -/
def proposition5 :
    VertEquivalence IDisc.{v₂, u₂, v₁, u₁} DiscOpfibCat.{v₂, u₂, v₁, u₁} ×
      VertEquivalence ICatLax.{v₂, u₂, v₁, u₁} SplitOpfibLax.{v₂, u₂, v₁, u₁} ×
      VertEquivalence Fibration.Straightening.ICatOpLax.{v₂, u₂, v₁, u₁}
        SplitFibLax.{v₂, u₂, v₁, u₁} ×
      VertEquivalence Straightening.IProf.{u₂, v₁, u₁} DisplayedCat.{u₂, u₂, v₁, u₁} ×
      CartesianFunctor (𝟭 Cat.{u, u}) IDisc.{u, u, u, u} DiscOpfibCat.{u, u, u, u} ×
      CartesianFunctor (𝟭 Cat.{u, u}) ICatLax.{u, u, u, u} SplitOpfibLax.{u, u, u, u} ×
      CartesianFunctor (𝟭 Cat.{u, u}) Fibration.Straightening.ICatOpLax.{u, u, u, u}
        SplitFibLax.{u, u, u, u} ×
      CartesianFunctor (𝟭 Cat.{v₁, u₁}) Straightening.IProf.{u₂, v₁, u₁}
        DisplayedCat.{u₂, u₂, v₁, u₁} :=
  ⟨Discrete.Straightening.straighteningEquiv, Opfibration.Straightening.straighteningEquivLax,
    Fibration.Straightening.straighteningEquivLax, Straightening.straighteningEquiv,
    unstraightenDiscCartesian, unstraightenCatCartesian, unstraightenCatOpCartesian,
    Straightening.unstraightenCartesian⟩

/-- **Definition 6**: the discrete, covariant, contravariant and displayed category models, full
split comprehension categories over `Cat`, whose comprehension is induced by the unstraightening:
it is a strict map into the corresponding model of Definition 3. -/
def definition6 :
    (SplitComprehension IDisc.{u, u, u, u} × FullComprehension IDisc.{u, u, u, u} ×
        StrictComprehensionMap (𝟭 Cat.{u, u}) IDisc.{u, u, u, u} DiscOpfibCat.{u, u, u, u}) ×
      (SplitComprehension ICatLax.{u, u, u, u} × FullComprehension ICatLax.{u, u, u, u} ×
        StrictComprehensionMap (𝟭 Cat.{u, u}) ICatLax.{u, u, u, u} SplitOpfibLax.{u, u, u, u}) ×
      (SplitComprehension Fibration.Straightening.ICatOpLax.{u, u, u, u} ×
        FullComprehension Fibration.Straightening.ICatOpLax.{u, u, u, u} ×
        StrictComprehensionMap (𝟭 Cat.{u, u}) Fibration.Straightening.ICatOpLax.{u, u, u, u}
          SplitFibLax.{u, u, u, u}) ×
      (SplitComprehension Straightening.IProf.{u, u, u} ×
        FullComprehension Straightening.IProf.{u, u, u} ×
        StrictComprehensionMap (𝟭 Cat.{u, u}) Straightening.IProf.{u, u, u}
          DisplayedCat.{u, u, u, u}) :=
  ⟨⟨DiscreteModel.splitComprehension, DiscreteModel.fullComprehension,
      unstraightenDiscComprehensionMap⟩,
    ⟨CatModel.splitComprehension, CatModel.fullComprehension, unstraightenCatComprehensionMap⟩,
    ⟨CatOpModel.splitComprehension, CatOpModel.fullComprehension,
      unstraightenCatOpComprehensionMap⟩,
    ⟨DisplayedModel.splitComprehension, DisplayedModel.fullComprehension,
      unstraightenDisplayedComprehensionMap⟩⟩

/-- **Remark 7**, its last sentence: `DispCat(A)` is, up to isomorphism, the category of
displayed categories over `A`: straightening and unstraightening are inverse vertical functors. -/
theorem remark7 :
    Straightening.straighten ⋙ᵥ Straightening.unstraighten =
        VertFunctor.id DisplayedCat.{u, u, v₁, u₁} ∧
      Straightening.unstraighten ⋙ᵥ Straightening.straighten =
        VertFunctor.id Straightening.IProf.{u, v₁, u₁} :=
  ⟨Straightening.straighten_comp_unstraighten, Straightening.unstraighten_comp_straighten⟩

/-- **Definition 8** (CwFs): the CwFs of the discrete, covariant, contravariant and displayed
category models, whose presheaves `Ty_k` and `Tm_k` give the objects of the fibres and the
sections of their comprehensions (`Displayed.toCwF_ty_obj`, `Displayed.toCwF_tm_obj`). -/
def definition8 :
    CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} ×
      CwF.{u + 1, u} Cat.{u, u} :=
  ⟨IDisc.{u, u, u, u}.toCwF, ICatLax.{u, u, u, u}.toCwF,
    Fibration.Straightening.ICatOpLax.{u, u, u, u}.toCwF, Straightening.IProf.{u, u, u}.toCwF⟩

/-- **Proposition 10** (soundness of TTT₀): together, the four models of Definition 6 model the
rules of TTT₀, four copies of MLTT that share their contexts. Their common category of contexts is
`Cat`, in which the empty context `⋄`, the category `ctx₀` with one object, is terminal (Ctx-Emp),
and each is a CwF (Definition 8), whose context extension, variable `Tm.var` and substitution
interpret Ctx-Ext, Var, and Weak and Subst, the substitutions along the projections and along the
sections of terms. The interpretation of the syntax itself is not formalized. -/
def proposition10 :
    Limits.IsTerminal ctx₀.{u} ×
      (CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} ×
        CwF.{u + 1, u} Cat.{u, u}) :=
  ⟨isTerminalDiscrete'PUnit, definition8⟩

/-- **Proposition 13**: strict maps from the discrete model to the category model, and from the
covariant and contravariant category models to the displayed model. ◇-Swap: the fibres of the
category model and of the contravariant one over the empty context `ctx₀` are isomorphic, by
`swapFiber`, bijective on objects (◇-Swap-Ty, `swapTyEquiv`, and the types are equal,
`ty_ctx₀_eq`, with `swapTy` the identity across the equality) and fully faithful, and the
comprehensions agree on them: the context extensions are isomorphic over `ctx₀`, naturally, so the
terms are the same (◇-Swap-Tm). Lift-Intro and Lift-Elim: along a strict map over the
identity, the terms of `A` are those of its image. Lift-Ext: the context extensions are the same.
-/
def proposition13 :
    StrictComprehensionMap (𝟭 Cat.{u, u}) IDisc.{u, u, u, u} ICatLax.{u, u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) ICatLax.{u, u, u, u} Straightening.IProf.{u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) Fibration.Straightening.ICatOpLax.{u, u, u, u}
        Straightening.IProf.{u, u, u} ×'
      (ICatLax.{u, u}.Ty ctx₀ ≃ Fibration.Straightening.ICatOpLax.{u, u}.Ty ctx₀) ×'
      (Fibration.Straightening.ICatOpLax.{u, u, u, u}.Ty ctx₀ = ICatLax.{u, u, u, u}.Ty ctx₀) ×'
      (∀ A : ICatLax.{u, u}.Ty ctx₀.{u}, swapTy A ≍ A) ×'
      swapFiber.{u}.FullyFaithful ×'
      ((∀ A : ICatLax.{u, u}.Ty ctx₀, (swapExtIso A).hom ≫ 𝐩 (swapTy A) = 𝐩 A) ∧
        ∀ {A B : ICatLax.{u, u}.Fiber ctx₀} (α : A ⟶ B),
          ICatLax.extMap α ≫ (swapExtIso B).hom =
            (swapExtIso A).hom ≫ Fibration.Straightening.ICatOpLax.extMap (swapFiber.map α)) ×'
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
    swapTyEquiv, ty_ctx₀_eq, swapTy_heq, swapFiberFullyFaithful,
    ⟨swapExtIso_hom_proj, swapExtIso_naturality⟩,
    swapTmEquiv, fun M => M.tmEquiv, by intros; rfl⟩

/-- **Proposition 14** (universes): Coquand-style universes in the category model of the discrete,
covariant and contravariant types of a lower level; the last is the opposite of the second. -/
def proposition14 :
    HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} SmallIDisc.{v} ×'
      HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} CatModel.SmallICat.{v} ×'
      HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} CatOpModel.SmallICatOp.{v} ×'
      (∀ Γ : Cat.{v + 1, v + 1}, Uop Γ = CatModel.op (CatModel.U Γ)) :=
  ⟨hasUniverseDisc, CatModel.hasUniverse, hasUniverseOp, Uop_eq_op⟩

/-- **Proposition 16** (Σ and unit types): the four category models have strictly stable Σ-types
and unit types, and the three strict inclusions of Proposition 13 preserve them strictly. -/
def proposition16 :
    HasSigma IDisc.{u, u, u, u} ×' HasSigma ICatLax.{u, u, u, u} ×'
      HasSigma Fibration.Straightening.ICatOpLax.{u, u, u, u} ×'
      HasSigma Straightening.IProf.{u, u, u} ×'
      HasUnit IDisc.{u, u, u, u} ×' HasUnit ICatLax.{u, u, u, u} ×'
      HasUnit Fibration.Straightening.ICatOpLax.{u, u, u, u} ×'
      HasUnit Straightening.IProf.{u, u, u} ×'
      (forgetComprehensionMap.{u}.PreservesSigma ∧ forgetComprehensionMap.{u}.PreservesUnit ∧
        catToDispComprehensionMap.{u}.PreservesSigma ∧
        catToDispComprehensionMap.{u}.PreservesUnit ∧
        catOpToDispComprehensionMap.{u}.PreservesSigma ∧
        catOpToDispComprehensionMap.{u}.PreservesUnit) :=
  ⟨DiscreteModel.hasSigma, CatModel.hasSigma, CatOpModel.hasSigma, DisplayedModel.hasSigma,
    DiscreteModel.hasUnit, CatModel.hasUnit, CatOpModel.hasUnit, DisplayedModel.hasUnit,
    forgetComprehensionMap_preservesSigma, forgetComprehensionMap_preservesUnit,
    catToDispComprehensionMap_preservesSigma, catToDispComprehensionMap_preservesUnit,
    catOpToDispComprehensionMap_preservesSigma, catOpToDispComprehensionMap_preservesUnit⟩

/-- **Proposition 20** (opposite types), for the discrete, covariant and contravariant models:
op-Inv, stability under substitution, op-Disc if empty types are unique, and the strict
preservation of opposites by the inclusion of the discrete model. -/
theorem proposition20 :
    (∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ), DiscreteModel.op (DiscreteModel.op A) = A) ∧
      (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ), CatModel.op (CatModel.op A) = A) ∧
      (∀ {Γ : Cat.{u, u}} (A : Fibration.Straightening.ICatOpLax.{u, u}.Ty Γ),
        CatOpModel.op (CatOpModel.op A) = A) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : IDisc.{u, u}.Ty Γ),
        (DiscreteModel.op A)⦃σ⦄ = DiscreteModel.op A⦃σ⦄) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : ICatLax.{u, u}.Ty Γ),
        (CatModel.op A)⦃σ⦄ = CatModel.op A⦃σ⦄) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : Fibration.Straightening.ICatOpLax.{u, u}.Ty Γ),
        (CatOpModel.op A)⦃σ⦄ = CatOpModel.op A⦃σ⦄) ∧
      (EmptyUnique.{u} → ∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ), DiscreteModel.op A = A) ∧
      (∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ),
        forgetComprehensionMap.toPre.obj (DiscreteModel.op A) =
          CatModel.op (forgetComprehensionMap.toPre.obj A)) :=
  ⟨DiscreteModel.op_op, CatModel.op_op, CatOpModel.op_op, DiscreteModel.pull_op,
    CatModel.pull_op, CatOpModel.pull_op, DiscreteModel.op_eq_self,
    forgetComprehensionMap_obj_op⟩

/-- **Proposition 22** (Hom-types), for the covariant and discrete models: Hom-Form, a discrete type
stable under substitution, its strict preservation by the inclusion of the discrete model, and
Hom-Disc if empty types are unique. -/
theorem proposition22 :
    (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a : Tm(Γ, CatModel.op A))
        (b : Tm(Γ, A)), (homAt a b)⦃σ⦄ = homAt (A := A⦃σ⦄) a⦃σ⦄ b⦃σ⦄) ∧
      (∀ {Γ : Cat.{u, u}} {A : IDisc.{u, u}.Ty Γ} (a : Tm(Γ, DiscreteModel.op A)) (b : Tm(Γ, A)),
        homDiscAt a b = homAt (A := forgetComprehensionMap.toPre.obj A)
          (forgetComprehensionMap.tmEquiv a) (forgetComprehensionMap.tmEquiv b)) ∧
      (∀ {Γ : Cat.{u, u}} (hE : EmptyUnique.{u}) {A : IDisc.{u, u}.Ty Γ} (a b : Tm(Γ, A)),
        Tm(Γ, homDiscAt (OverCat.Tm.toOp hE a) b) → a = b) :=
  ⟨pull_homAt, homDiscAt_eq, eq_of_homDiscAt⟩

/-! ## Section 3: dependent 2-sided fibrations and twisted types -/

/-- **Remark 29** (D2SFibs as fibrations in a 2-category): a split fibration in a 2-category with
comma objects is an algebra of the 2-monad `R'` of the dual comma AWFS, through the comma objects
`B/f`; in `Cat` these are the split fibrations. The split opfibrations over `A` form a 2-category
`SplitOpfibStr₂ A` with comma objects, and for `C` doubly displayed over `B` with given
pushforwards, the split D2SFib structures on `C` are the `R'`-algebra structures on the projection
`q : C.total ⟶ B` in it. -/
def remark29 :
    (∀ {E : Cat.{u, u}} (D : Displayed.{u, u} E), SplitFib D ≃ Fibration.RAlgStr E D) ×'
      (∀ (A : Type u₁) [Category.{v₁} A], TwoCategory.HasCommas (SplitOpfibStr₂.{u} A)) ×'
      (∀ {A : Type u₁} [Category.{v₁} A] {B : SplitOpfibStr₂.{u} A}
        (C : DoubleDisplayed.{u, u} B.D) [p : DoubleDisplayed.SplitD2SPush C],
        {s : DoubleDisplayed.SplitD2SFib C //
            @DoubleDisplayed.SplitD2SFib.toSplitD2SPush _ _ _ _ C s = p} ≃
          DoubleDisplayed.D2SFib.RAlgStr₂ C) :=
  ⟨Fibration.splitFibEquiv, fun _ _ => SplitOpfibStr₂.hasCommas,
    fun C _ => DoubleDisplayed.D2SFib.splitD2SFibEquivRAlg C⟩

/-- **Lemma 31**: the pullback of a split D2SFib along an opcartesian functor is a split D2SFib,
and this makes the D2SFibs a split fibration over the split opfibrations. -/
def lemma31 :
    (∀ {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A} [SplitOpfib B]
        {A' : Type u₄} [Category.{v₄} A'] {B' : Displayed.{v₅, u₅} A'} [SplitOpfib B']
        {F : A ⥤ A'} (H : OpcartesianFunctor F B B') (C' : DoubleDisplayed.{v₆, u₆} B')
        [DoubleDisplayed.SplitD2SFib C'],
        DoubleDisplayed.SplitD2SFib (C'.reindex H.toDispFunctor)) ×
      DoubleDisplayed.SplitDDFib DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  ⟨fun H C' => DoubleDisplayed.reindexSplitD2SFib H C', DoubleDisplayed.D2SFibStr.splitDDFib⟩

/-- **Proposition 32** (straightening–unstraightening for D2SFibs): an equivalence between
dependent profunctors over `ICatStr` and split D2SFibs over `SplitOpfibStr`, over the equivalence
`ICatStr ≃ SplitOpfibStr`, and, as in the paper, between dependent profunctors and D2SFibs both
fibred over `ICatStr` (`D2SFibICat`, the reindexing of `D2SFibStr`), over its identity; both
split fibrations over their bases. -/
def proposition32 :
    DoubleDisplayed.EquivalenceOver
        Opfibration.Straightening.straighteningEquivStr.{v₂, u₂, v₁, u₁}
        DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
        DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} ×
      DoubleDisplayed.EquivalenceOver
        (Displayed.VertEquivalence.refl Opfibration.Straightening.ICatStr.{v₂, u₂, v₁, u₁})
        DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
        DoubleDisplayed.D2SFib.Straightening.D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁} ×
      DoubleDisplayed.SplitDDFib DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁} ×
      DoubleDisplayed.SplitDDFib DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  ⟨DoubleDisplayed.D2SFib.Straightening.straighteningEquiv,
    DoubleDisplayed.D2SFib.Straightening.straighteningEquivICat, DoubleDisplayed.DProf.splitDDFib,
    DoubleDisplayed.D2SFibStr.splitDDFib⟩

/-- **Remark 33** (Street's two-sided fibrations): a category over `A × B` is a split two-sided
fibration in Street's sense exactly when it is a split D2SFib over the constant family
`∫ (constCat A B)`; profunctors `A × Bᵒᵖ ⥤ Cat` are the dependent profunctors over `constCat A B`;
and Street's equivalence `Prof(A, B) ≃ 2SFib(A, B)`, whose functor is the two-sided Grothendieck
construction, commutes with the straightening of D2SFibs, `DProf ≃ D2SFib`, over `constCat A B`,
through these inclusions. Fibred over `Cat × Cat`, Street's equivalence `Prof ≃ 2SFib` commutes with
the inclusions into `DProf` and `D2SFib`, over the inclusion of `Cat × Cat` into `ICat`. -/
def remark33 :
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

/-- **Proposition 34** (twisted types): the twist of a type of the category model in context
`Γ ▹ Bᵒᵖ` is a type of the displayed model in context `Γ ▹ B`, with Twist-Weak, Twist-Disc
(through the rule op-Disc), and stability under substitution. -/
theorem proposition34 :
    (∀ {Γ : Cat.{u, u}} (B C : ICatLax.{u, u}.Ty Γ), twist (C⦃𝐩 (Bᵒᵖ)⦄) = (catToDisp C)⦃𝐩 B⦄) ∧
      (∀ {Γ : Cat.{u, u}} (B : IDisc.{u, u}.Ty Γ) (C : ICatLax.{u, u}.Ty (Γ ▹ DiscreteModel.op B)),
        twist (B := B.toFunctor) C = catToDisp C) ∧
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {B : ICatLax.{u, u}.Ty Γ}
        (C : ICatLax.{u, u}.Ty (Γ ▹ Bᵒᵖ)), (twist C)⦃𝐪(σ, B)⦄ = twist (C⦃𝐪(σ, Bᵒᵖ)⦄)) :=
  ⟨twist_weak, twist_disc, pull_twist⟩

/-- **Proposition 36**: the context `Γ ▹ b : A ▹ a : A ▹ f : Hom_A(ā, b)` of the twisted Hom-type
is `Γ ▹ A^→`, the context extension by the arrow categories of the values of `A`, and under this
isomorphism its projection to `Γ ▹ b : A ▹ a : A` is fibrewise `⟨cod, dom⟩`. -/
def proposition36 :
    (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
        ((Γ ▹ A ▹ A⦃𝐩 A⦄) ▹ twist (homFunctor A) : Cat.{u, u}) ≅ Γ ▹ arrowTy A) ×'
      (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
        (twistHomIso A).hom ≫ codDom A = 𝐩 (twist (homFunctor A))) :=
  ⟨twistHomIso, twistHomIso_hom_codDom⟩

/-! ## Section 4: Twisted Type Theory -/

/-- **Proposition 38** (Hom-Intro): `Γ ⊢ refl_a₀ : Homₐ(ā₀, a₀)`, stable under substitution. -/
def proposition38 :
    (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        Tm(Γ, ((twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄)⦃a₀.sec⦄)) ×'
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        (reflAt a₀)⦃σ⦄ = reflAt a₀⦃σ⦄) :=
  ⟨reflAt, reflAt_pull⟩

/-- **Proposition 39** (Hom-Elim and Hom-Comp), based at a term `a₀`: the motive `D` is in context
`Γ ▹ b : A ▹ f : Homₐ(ā₀, b)` and the premise `d` a term of `D[a₀/b, refl_a₀/f]`; Hom-Elim gives
`j(f, d)`, with `j(refl_a₀, d) ≡ d`, stable under substitution. -/
def proposition39 :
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

/-- **Proposition 40** (twisted function types): `Ā → B` is the twist of the function type
`Γ ▹ X : U ▹ Y : Uᵒᵖ ⊢ Y → X` substituted by the codes of `A` and `B`, its terms are those of `B`
in context `Γ ▹ a : A`, and both it and this bijection are stable under substitution. -/
def proposition40 :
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

/-- **Proposition 41** (opposites of Σ-types): the terms of `(Σ[A] B)ᵒᵖ` are the pairs of a term
`x` of `Aᵒᵖ` and a term of `Bᵒᵖ[x̄/a]`, from an isomorphism of contexts over `Γ`, naturally in
`Γ`. -/
def proposition41 :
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

/-- **Corollary 43** (soundness of TTT): the category model of TTT₀ validates all the rules of TTT
(Definition 42), each by the proposition that validates it: the Lift rules (Proposition 13),
universes (14), Σ- and unit types with Lift-Σ and Lift-𝟙 (16), Π-types (19), opposite types with
Lift-op (20), Hom-types with Lift-Hom (22), twisted types (34), Hom-Intro (38), Hom-Elim and
Hom-Comp (39), twisted function types (40) and the opposites of Σ-types (41). The contexts are the
categories `Cat.{v + 1, v + 1}`, where the universes of the types of level `v` are. -/
def corollary43 :
    type_of% @proposition13.{v + 1, v₁, u₁, v₃, u₃, v₄, u₄} ×' type_of% @proposition14.{v} ×'
      type_of% @proposition16.{v + 1} ×' type_of% @ComprehensionCategory.OverCat.hasPi.{v + 1} ×'
      type_of% @proposition20.{v + 1} ×' type_of% @proposition22.{v + 1} ×'
      type_of% @proposition34.{v + 1} ×' type_of% @proposition38.{v + 1} ×'
      type_of% @proposition39.{v + 1} ×' type_of% @proposition40.{v} ×'
      type_of% @proposition41.{v + 1} :=
  ⟨proposition13, proposition14, proposition16, ComprehensionCategory.OverCat.hasPi, proposition20,
    proposition22, proposition34, proposition38, proposition39, proposition40, proposition41⟩

/-! ## Section 5: applications -/

/-- **Proposition 44** (directed univalence): for a contravariant type `A` and a discrete type `B`,
the terms of `A → B` are those of `Hom_U(A, B)`, and for a covariant `A`, the terms of `Ā → B`
are those of `Hom_U(Ā, B)`, both naturally in `Γ`. -/
def proposition44 :
    (∀ {Γ : Cat.{v + 1, v + 1}} (A : Op' Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ),
        Tm(Γ, funU A B) ≃ Tm(Γ, homU A B)) ×'
      (∀ {Γ : Cat.{v + 1, v + 1}} {A : Op' Γ ⥤ Cat.{v, v}} {B : IDiscOb.{v, v} Γ}
        {Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) (t : Tm(Γ, funU A B)),
        (dunivTmEquiv A B t)⦃σ⦄.castTy (homU_pull A B σ) =
          dunivTmEquiv (Fibration.Straightening.reindex σ.toFunctor A) (SmallIDisc.pull σ B)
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
/-- **Proposition 54**: straightening and unstraightening are inverse on each fibre: the unit
`P ≅ Ψ(Φ(P))` by identity functors, and the counit `Φ(Ψ(E)) ⟶ E` with its inverse `ε`. -/
def proposition54 :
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
