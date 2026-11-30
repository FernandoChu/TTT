import ComprehensionCategory.Readme
import DoubleDisplayed.Readme
import Displayed.Readme
import Paper.HomContexts

/-!
# Directed type theory, with a twist: statements

The numbered definitions and results of the paper *Directed type theory, with a twist* (Chu,
North) that link to the formalization, in the paper's order, each as one declaration named after
its number in the paper (`Paper.definition2`, `Paper.proposition35`, …), which the paper links to
in the documentation. Its docstring is the paper's statement, its type the statement in Lean, and
its value the declarations of the library, so that the build checks the statement against them.

A statement that the library splits into several declarations bundles them, in the order of the
paper's statement: a conjunction `∧` of propositions, a product `×` of data, and a `×'` (`PProd`)
of both. Its docstring lists the components, each with its declaration in the library.
-/

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

namespace Paper

open CategoryTheory Displayed ComprehensionCategory OverCat CatModel DiscreteModel
  Opfibration.Straightening Displayed.Discrete.Straightening

open scoped Displayed Displayed.Opfibration.Straightening

/-! ## Section 2: category models of MLTT -/

/-- **Definition 2** (Comprehension categories): over a category with a chosen terminal object, a
comprehension structure on a fibration, full comprehension categories, and split ones.

1. A comprehension structure on a cloven fibration (`Displayed.Comprehension`).
2. Full comprehension categories (`Displayed.FullComprehension`).
3. Split comprehension categories (`Displayed.SplitComprehension`). -/
def definition2 :
    ({C : Type u} → [Category.{v} C] → (one : C) → Limits.IsTerminal one →
      (D : Displayed.{v₂, u₂} C) → [Fib D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (one : C) → Limits.IsTerminal one →
      (D : Displayed.{v₂, u₂} C) → [Fib D] → [Comprehension D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (one : C) → Limits.IsTerminal one →
      (D : Displayed.{v₂, u₂} C) → Type _) :=
  ⟨fun _ _ D _ => Comprehension D, fun _ _ D _ _ => FullComprehension D,
    fun _ _ D => SplitComprehension D⟩

/-- **Definition 3** (Non-split comprehension categories over `Cat`): the discrete opfibration,
split opfibration, split fibration and functor pseudo-models.

1. The discrete opfibration pseudo-model
   (`ComprehensionCategory.OverCat.FibredModel.discOpfibFullComprehension`).
2. The split opfibration pseudo-model
   (`ComprehensionCategory.OverCat.FibredModel.splitOpfibFullComprehension`).
3. The split fibration pseudo-model
   (`ComprehensionCategory.OverCat.FibredModel.splitFibFullComprehension`).
4. The functor pseudo-model, on displayed categories
   (`ComprehensionCategory.OverCat.FibredModel.displayedCatFullComprehension`). -/
def definition3 :
    FullComprehension DiscOpfibCat.{u, u, u, u} × FullComprehension SplitOpfibLax.{u, u, u, u} ×
      FullComprehension SplitFibLax.{u, u, u, u} × FullComprehension DisplayedCat.{u, u, u, u} :=
  ⟨FibredModel.discOpfibFullComprehension, FibredModel.splitOpfibFullComprehension,
    FibredModel.splitFibFullComprehension, FibredModel.displayedCatFullComprehension⟩

/-- **Definition 4** (`𝒯_s, 𝒯_+, 𝒯_-, 𝒯_d`): the categories of types of the split models, split
fibrations over `Cat`.

1. `𝒯_s`, the discrete types (`Displayed.IDisc.splitFib`).
2. `𝒯_+`, the covariant types (`Displayed.ICatLax.splitFib`).
3. `𝒯_-`, the contravariant types (`Displayed.ICatOpLax.splitFib`).
4. `𝒯_d`, the displayed types (`Displayed.IProf.splitFib`). -/
def definition4 :
    SplitFib IDisc.{v₂, u₂, v₁, u₁} × SplitFib ICatLax.{v₂, u₂, v₁, u₁} ×
      SplitFib ICatOpLax.{v₂, u₂, v₁, u₁} ×
      SplitFib IProf.{u₂, v₁, u₁} :=
  ⟨IDisc.splitFib, ICatLax.splitFib, ICatOpLax.splitFib,
    IProf.splitFib⟩

/-- **Proposition 5** (Straightening-unstraightening): fibred equivalences `𝒯_s ≃ DiscOpfib`, `𝒯_+ ≃
SplitOpfib`, `𝒯_- ≃ SplitFib` and `𝒯_d ≃ Cat^→` over `Cat`.

1. `𝒯_s ≃ DiscOpfib` (`Displayed.Discrete.Straightening.straighteningEquiv`).
2. `𝒯_+ ≃ SplitOpfib` (`Displayed.Opfibration.Straightening.straighteningEquivLax`).
3. `𝒯_- ≃ SplitFib` (`Displayed.Fibration.Straightening.straighteningEquivLax`).
4. `𝒯_d ≃ Cat^→` (`Displayed.Straightening.straighteningEquiv`).

Each is fibred, as every equivalence over `Cat` is (`Displayed.VertEquivalence.fibred`). -/
def proposition5 :
    FibredEquivalence IDisc.{v₂, u₂, v₁, u₁} DiscOpfibCat.{v₂, u₂, v₁, u₁} ×
      FibredEquivalence ICatLax.{v₂, u₂, v₁, u₁} SplitOpfibLax.{v₂, u₂, v₁, u₁} ×
      FibredEquivalence ICatOpLax.{v₂, u₂, v₁, u₁} SplitFibLax.{v₂, u₂, v₁, u₁} ×
      FibredEquivalence IProf.{u₂, v₁, u₁} DisplayedCat.{u₂, u₂, v₁, u₁} :=
  ⟨Discrete.Straightening.straighteningEquiv.fibred,
    Opfibration.Straightening.straighteningEquivLax.fibred,
    Fibration.Straightening.straighteningEquivLax.fibred, Straightening.straighteningEquiv.fibred⟩

/-- **Definition 6** (Split comprehension categories over `Cat`): the discrete, covariant,
contravariant and displayed category models, whose comprehension `χ_k` is the unstraightening
`(⊳ᵏ)*` followed by the forgetful functor into `Cat^→`.

1. The discrete category model
   (`ComprehensionCategory.OverCat.DiscreteModel.fullSplitComprehension`).
2. The covariant category model (`ComprehensionCategory.OverCat.CatModel.fullSplitComprehension`).
3. The contravariant category model
   (`ComprehensionCategory.OverCat.CatOpModel.fullSplitComprehension`).
4. The displayed category model
   (`ComprehensionCategory.OverCat.DisplayedModel.fullSplitComprehension`). -/
def definition6 :
    FullSplitComprehension IDisc.{u, u, u, u} × FullSplitComprehension ICatLax.{u, u, u, u} ×
      FullSplitComprehension ICatOpLax.{u, u, u, u} × FullSplitComprehension IProf.{u, u, u} :=
  ⟨DiscreteModel.fullSplitComprehension, CatModel.fullSplitComprehension,
    CatOpModel.fullSplitComprehension, DisplayedModel.fullSplitComprehension⟩

/-- **Remark 7**, its last sentence: the fibre of `𝒯_d` over `A` is isomorphic to the category of
displayed categories over `A`, as `𝒯_d` and `DisplayedCat` are isomorphic over `Cat`. -/
def remark7 : VertIso IProf.{u, v₁, u₁} DisplayedCat.{u, u, v₁, u₁} :=
  Straightening.straighteningIso

/-- **Definition 8**: the presheaves `Ty_k` and `Tm_k` of types and terms of the CwFs on `Cat` of
the four category models.

1. The CwF of the discrete category model, `Displayed.toCwF` of `Displayed.IDisc`.
2. The CwF of the covariant category model, `Displayed.toCwF` of `Displayed.ICatLax`.
3. The CwF of the contravariant category model, `Displayed.toCwF` of `Displayed.ICatOpLax`.
4. The CwF of the displayed category model, `Displayed.toCwF` of `Displayed.IProf`. -/
def definition8 :
    CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} ×
      CwF.{u + 1, u} Cat.{u, u} :=
  ⟨IDisc.{u, u, u, u}.toCwF, ICatLax.{u, u, u, u}.toCwF,
    ICatOpLax.{u, u, u, u}.toCwF, IProf.{u, u, u}.toCwF⟩

/-- **Proposition 10** (Soundness): together, the four category models model the rules of TTT₀: they
share `Cat`, whose terminal object `ctx₀` interprets the empty context, and are CwFs, which
interpret context extension, variables, weakening and substitution.

1. The empty context `ctx₀` is terminal in `Cat` (`CategoryTheory.isTerminalDiscrete'PUnit`).
2. The CwFs of the four category models (`Paper.definition8`). -/
def proposition10 :
    Limits.IsTerminal ctx₀.{u} ×
      (CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} ×
        CwF.{u + 1, u} Cat.{u, u}) :=
  ⟨isTerminalDiscrete'PUnit, definition8⟩

/-- **Proposition 13**: strict comprehension category morphisms between the models;
`Ty_+(ctx₀) = Ty_-(ctx₀)`, and `χ_+` and `χ_-` agree on these types.

1. From the discrete to the covariant category model
   (`ComprehensionCategory.OverCat.forgetComprehensionMap`).
2. From the covariant to the displayed category model
   (`ComprehensionCategory.OverCat.catToDispComprehensionMap`).
3. From the contravariant to the displayed category model
   (`ComprehensionCategory.OverCat.catOpToDispComprehensionMap`).
4. `Ty_+(ctx₀) = Ty_-(ctx₀)` (`ComprehensionCategory.OverCat.ty_ctx₀_eq`).
5. `χ_+` and `χ_-` agree on these types (`ComprehensionCategory.OverCat.compr_cast_ty_ctx₀`). -/
def proposition13 :
    StrictComprehensionMap (𝟭 Cat.{u, u}) IDisc.{u, u, u, u} ICatLax.{u, u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) ICatLax.{u, u, u, u} IProf.{u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) ICatOpLax.{u, u, u, u} IProf.{u, u, u} ×'
      (ICatLax.{u, u, u, u}.Ty ctx₀ = ICatOpLax.{u, u, u, u}.Ty ctx₀) ×'
      (∀ A : ICatLax.{u, u}.Ty ctx₀.{u},
        CatOpModel.compr.obj (cast ty_ctx₀_eq.symm A) = CatModel.compr.obj A) :=
  ⟨forgetComprehensionMap, catToDispComprehensionMap, catOpToDispComprehensionMap,
    ty_ctx₀_eq.symm, compr_cast_ty_ctx₀⟩

/-- **Proposition 14** (Universes): Coquand universes `U_s`, `U_+` and `U_-` in the covariant
category model.

1. `U_s`, classifying the discrete types (`ComprehensionCategory.OverCat.hasUniverseDisc`).
2. `U_+`, classifying the covariant types (`ComprehensionCategory.OverCat.CatModel.hasUniverse`).
3. `U_-`, classifying the contravariant types (`ComprehensionCategory.OverCat.hasUniverseOp`). -/
def proposition14 :
    HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} SmallIDisc.{v} ×'
      HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} CatModel.SmallICat.{v} ×'
      HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} CatOpModel.SmallICatOp.{v} :=
  ⟨hasUniverseDisc, CatModel.hasUniverse, hasUniverseOp⟩

/-- **Proposition 16** (Σ-types): strictly stable Σ-types in the four models, strictly preserved by
the inclusions.

1. In the discrete category model (`ComprehensionCategory.OverCat.DiscreteModel.hasSigma`).
2. In the covariant category model (`ComprehensionCategory.OverCat.CatModel.hasSigma`).
3. In the contravariant category model (`ComprehensionCategory.OverCat.CatOpModel.hasSigma`).
4. In the displayed category model (`ComprehensionCategory.OverCat.DisplayedModel.hasSigma`).
5. Lift-Σ: the three inclusions preserve them
   (`ComprehensionCategory.OverCat.forgetComprehensionMap_preservesSigma`,
   `ComprehensionCategory.OverCat.catToDispComprehensionMap_preservesSigma`,
   `ComprehensionCategory.OverCat.catOpToDispComprehensionMap_preservesSigma`). -/
def proposition16 :
    HasSigma IDisc.{u, u, u, u} ×' HasSigma ICatLax.{u, u, u, u} ×'
      HasSigma ICatOpLax.{u, u, u, u} ×'
      HasSigma IProf.{u, u, u} ×'
      (forgetComprehensionMap.{u}.PreservesSigma ∧ catToDispComprehensionMap.{u}.PreservesSigma ∧
        catOpToDispComprehensionMap.{u}.PreservesSigma) :=
  ⟨DiscreteModel.hasSigma, CatModel.hasSigma, CatOpModel.hasSigma, DisplayedModel.hasSigma,
    forgetComprehensionMap_preservesSigma, catToDispComprehensionMap_preservesSigma,
    catOpToDispComprehensionMap_preservesSigma⟩

/-- **Proposition 19** (Π-types): Π-types in the covariant category model over contravariant
domains, `λ : Tm(Γ ▹⁻ a : A, B) ≅ Tm(Γ, Π_{a:A} B) : app`, strictly stable. -/
abbrev proposition19 : HasPi ICatOpLax.{u, u, u, u} ICatLax.{u, u, u, u} :=
  hasPi

/-- **Proposition 20** (Opposite types): op-Form, op-Inv, op-Disc and Lift-op, for `k ∈ {s, +, -}`.
op-Form is `ComprehensionCategory.OverCat.DiscreteModel.op`,
`ComprehensionCategory.OverCat.CatModel.op` and `ComprehensionCategory.OverCat.CatOpModel.op`.

1. Discrete types (`k = s`): op-Inv (`ComprehensionCategory.OverCat.DiscreteModel.op_op`),
   stability under substitution (`ComprehensionCategory.OverCat.DiscreteModel.pull_op`), and
   op-Disc (`ComprehensionCategory.OverCat.DiscreteModel.op_eq_self`).
2. Covariant types (`k = +`): op-Inv (`ComprehensionCategory.OverCat.CatModel.op_op`) and
   stability under substitution (`ComprehensionCategory.OverCat.CatModel.pull_op`).
3. Contravariant types (`k = -`): op-Inv (`ComprehensionCategory.OverCat.CatOpModel.op_op`) and
   stability under substitution (`ComprehensionCategory.OverCat.CatOpModel.pull_op`).
4. Lift-op: the inclusion of the discrete types into the covariant ones preserves opposites
   (`ComprehensionCategory.OverCat.forgetComprehensionMap_obj_op`). -/
theorem proposition20 :
    ((∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ), DiscreteModel.op (DiscreteModel.op A) = A) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : IDisc.{u, u}.Ty Γ),
        (DiscreteModel.op A)⦃σ⦄ = DiscreteModel.op A⦃σ⦄) ∧
      (∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ), DiscreteModel.op A = A)) ∧
    ((∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ), CatModel.op (CatModel.op A) = A) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : ICatLax.{u, u}.Ty Γ),
        (CatModel.op A)⦃σ⦄ = CatModel.op A⦃σ⦄)) ∧
    ((∀ {Γ : Cat.{u, u}} (A : ICatOpLax.{u, u}.Ty Γ), CatOpModel.op (CatOpModel.op A) = A) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : ICatOpLax.{u, u}.Ty Γ),
        (CatOpModel.op A)⦃σ⦄ = CatOpModel.op A⦃σ⦄)) ∧
    (∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ),
      forgetComprehensionMap.toPre.obj (DiscreteModel.op A) =
        CatModel.op (forgetComprehensionMap.toPre.obj A)) :=
  ⟨⟨DiscreteModel.op_op, DiscreteModel.pull_op, DiscreteModel.op_eq_self⟩,
    ⟨CatModel.op_op, CatModel.pull_op⟩, ⟨CatOpModel.op_op, CatOpModel.pull_op⟩,
    forgetComprehensionMap_obj_op⟩

/-- **Proposition 22** (Hom-types): Hom-Form, Lift-Hom and Hom-Disc, for `k ∈ {s, +}`.

1. Hom-Disc: for discrete types (`k = s`), a term of `Hom(a, b)`
   (`ComprehensionCategory.OverCat.homDiscAt`) gives `a = b`
   (`ComprehensionCategory.OverCat.eq_of_homDiscAt`).
2. Hom-Form for covariant types (`k = +`) (`ComprehensionCategory.OverCat.homAt`), stable under
   substitution (`ComprehensionCategory.OverCat.pull_homAt`).
3. Lift-Hom: the inclusion of the discrete types into the covariant ones preserves Hom-types
   (`ComprehensionCategory.OverCat.homDiscAt_eq`). -/
theorem proposition22 :
    (∀ {Γ : Cat.{u, u}} {A : IDisc.{u, u}.Ty Γ} (a b : Tm(Γ, A)),
      Tm(Γ, homDiscAt (OverCat.Tm.toOp a) b) → a = b) ∧
    (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a : Tm(Γ, CatModel.op A))
      (b : Tm(Γ, A)), (homAt a b)⦃σ⦄ = homAt (A := A⦃σ⦄) a⦃σ⦄ b⦃σ⦄) ∧
    (∀ {Γ : Cat.{u, u}} {A : IDisc.{u, u}.Ty Γ} (a : Tm(Γ, DiscreteModel.op A)) (b : Tm(Γ, A)),
      homDiscAt a b = homAt (A := forgetComprehensionMap.toPre.obj A)
        (forgetComprehensionMap.tmEquiv a) (forgetComprehensionMap.tmEquiv b)) :=
  ⟨eq_of_homDiscAt, pull_homAt, homDiscAt_eq⟩

/-! ## Section 3: dependent 2-sided fibrations and twisted types -/

/-- **Example 24**: for a covariant type `A` in the empty context, the interpretation of the context
`a : Aᵒᵖ ▹ b : A ▹ f : Hom_A(a, b)` is the twisted arrow category of `A ⟨⟩`. -/
def example24 (A : ICatLax.{u, u}.Ty ctx₀) :
    (ctx₀ ▹ Aᵒᵖ ▹ A⦃𝐩 Aᵒᵖ⦄ ▹
        forgetComprehensionMap.toPre.obj (homAt (varOp A) (varCo A)) : Cat.{u, u}) ≅
      Cat.of (TwistedArrow (A.obj pt₀)) :=
  twistedArrowIso A

/-- **Definition 25** (Dependent profunctors): the category `DProf`, whose objects are the triples
`(A, B, C)` with `C : A ⊳ Bᵒᵖ → Cat`; here doubly displayed over `ICatStr`, the category `ICat` of
indexed categories and strict transformations, a split fibration over it. -/
abbrev definition25 :
    DoubleDisplayed.SplitDDFib DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  DoubleDisplayed.DProf.splitDDFib

/-- **Definition 26** (Unstraightening of dependent profunctors): for `C : A ⊳ Bᵒᵖ → Cat`, the
category `A ⊳ B ▶ C`, here doubly displayed over `∫ B`, that is over `A ⊳ B`. Its total category is
isomorphic to the paper's `A ⊳ (Σ_{b:Bᵒᵖ} Cᵒᵖ)ᵒᵖ`
(`ComprehensionCategory.OverCat.unstraighteningIso`). -/
def definition26 {A : Type u₁} [Category.{v₁} A] {B : A ⥤ Cat.{v₂, u₂}}
    (C : (∫ (B ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) : DoubleDisplayed.{v₃, u₃} (∫ B) :=
  DoubleDisplayed.D2SFib.Straightening.Unstraightening C

/-- **Definition 29** (D2SFib): a split dependent 2-sided fibration from `A` to `B`, here doubly
displayed over a split opfibration `B`. -/
def definition29 {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A} [SplitOpfib B]
    (C : DoubleDisplayed.{v₃, u₃} B) : Type _ :=
  DoubleDisplayed.SplitD2SFib C

/-- **Remark 30**: D2SFibs are the fibrations in the 2-category `SplitOpfibStr₂ A` of split
opfibrations over `A`. -/
def remark30 {A : Type u₁} [Category.{v₁} A] {B : SplitOpfibStr₂.{u} A}
    (C : DoubleDisplayed.{u, u} B.D) [p : DoubleDisplayed.SplitD2SPush C] :
    {s : DoubleDisplayed.SplitD2SFib C //
        @DoubleDisplayed.SplitD2SFib.toSplitD2SPush _ _ _ _ C s = p} ≃
      DoubleDisplayed.D2SFib.RAlgStr₂ C :=
  DoubleDisplayed.D2SFib.splitD2SFibEquivRAlg C

/-- **Definition 31** (Cartesian functors between D2SFibs): here over any opcartesian functor `H`;
over the identity, the morphisms of `D2SFib(A, B)` (`D2SFibCat B`). -/
def definition31 {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A}
    [SplitOpfib B] {A' : Type u₄} [Category.{v₄} A'] {B' : Displayed.{v₅, u₅} A'}
    [SplitOpfib B'] {F : A ⥤ A'} (H : OpcartesianFunctor F B B') (C : DoubleDisplayed.{v₃, u₃} B)
    (C' : DoubleDisplayed.{v₆, u₆} B') [DoubleDisplayed.SplitD2SFib C]
    [DoubleDisplayed.SplitD2SFib C'] : Type _ :=
  DoubleDisplayed.D2SFibMap H C C'

/-- **Lemma 32**: D2SFibs pull back along cartesian functors of split opfibrations, which induces a
fibred category `D2SFib` over `ICat`, here split.

1. The pullback of a split D2SFib along an opcartesian functor of split opfibrations
   (`DoubleDisplayed.reindexSplitD2SFib`).
2. The D2SFibs over `ICat` are a split fibration
   (`DoubleDisplayed.D2SFib.Straightening.D2SFibICat.splitDDFib`). -/
def lemma32 :
    (∀ {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A} [SplitOpfib B]
        {A' : Type u₄} [Category.{v₄} A'] {B' : Displayed.{v₅, u₅} A'} [SplitOpfib B']
        {F : A ⥤ A'} (H : OpcartesianFunctor F B B') (C' : DoubleDisplayed.{v₆, u₆} B')
        [DoubleDisplayed.SplitD2SFib C'],
        DoubleDisplayed.SplitD2SFib (C'.reindex H.toDispFunctor)) ×
      DoubleDisplayed.SplitDDFib
        DoubleDisplayed.D2SFib.Straightening.D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  ⟨fun H C' => DoubleDisplayed.reindexSplitD2SFib H C',
    DoubleDisplayed.D2SFib.Straightening.D2SFibICat.splitDDFib⟩

/-- **Proposition 33** (Straightening-unstraightening for D2SFibs): a fibred equivalence `Φ : DProf
≃ D2SFib` over `ICat`. -/
def proposition33 :
    DoubleDisplayed.FibredEquivalenceOver
      (Displayed.VertEquivalence.refl ICatStr.{v₂, u₂, v₁, u₁})
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.D2SFib.Straightening.D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  DoubleDisplayed.D2SFib.Straightening.straighteningEquivICat.fibred

/-- **Remark 34**: Street's 2-sided fibrations are the D2SFibs over constant families, profunctors
and 2-sided fibrations embed into dependent profunctors and D2SFibs, and through these embeddings
Street's equivalence `Prof ≃ 2SFib` commutes with `DProf ≃ D2SFib`.

1. Street's split two-sided fibrations are the split D2SFibs over constant families
   (`DoubleDisplayed.splitD2SFibEquiv`).
2. The embedding of profunctors into dependent profunctors, over the embedding
   `DoubleDisplayed.constFunctor` of `Cat × Cat` into `ICat` (`DoubleDisplayed.profIncl`).
3. The embedding of two-sided fibrations into D2SFibs, over `DoubleDisplayed.constFunctor`
   (`DoubleDisplayed.twoSidedIncl`).
4. The square commutes: Street's equivalence (`DoubleDisplayed.streetEquivFibred`) followed by the
   embedding of two-sided fibrations is the embedding of profunctors followed by the
   unstraightening of `DProf ≃ D2SFib` (`DoubleDisplayed.streetFunctor_comp_twoSidedIncl`). -/
def remark34 :
    (∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
      (E : Displayed.{v₃, u₃} (A × B)),
      DoubleDisplayed.SplitTwoSidedFib E ≃
        DoubleDisplayed.SplitD2SFib (DoubleDisplayed.ofProd E)) ×'
    DispFunctor DoubleDisplayed.constFunctor.{v₂, u₂, v₁, u₁}
      DoubleDisplayed.Prof.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}.overTotal ×'
    DispFunctor DoubleDisplayed.constFunctor.{v₂, u₂, v₁, u₁}
      DoubleDisplayed.TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.D2SFib.Straightening.D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁}.overTotal ×'
    DispFunctor.comp DoubleDisplayed.streetEquivFibred.{v₃, u₃, v₂, u₂, v₁, u₁}.functor
        DoubleDisplayed.twoSidedIncl.{v₃, u₃, v₂, u₂, v₁, u₁} =
      DispFunctor.comp DoubleDisplayed.profIncl.{v₃, u₃, v₂, u₂, v₁, u₁}
        (DoubleDisplayed.DDFunctor.overTotal
          DoubleDisplayed.D2SFib.Straightening.straighteningEquivICat.functor) :=
  ⟨DoubleDisplayed.splitD2SFibEquiv, DoubleDisplayed.profIncl, DoubleDisplayed.twoSidedIncl,
    DoubleDisplayed.streetFunctor_comp_twoSidedIncl⟩

/-- **Proposition 35** (Twisted types): Twist, Twist-Weak and Twist-Disc.

1. Twist: a type in context `Γ ▹ Bᵒᵖ` has a twist, a type of the displayed model in context
   `Γ ▹ B` (`ComprehensionCategory.OverCat.twist`).
2. The twist is stable under substitution (`ComprehensionCategory.OverCat.pull_twist`).
3. Twist-Weak: the twist of a type weakened from `Γ` is its weakening, as a displayed type
   (`ComprehensionCategory.OverCat.twist_weak`).
4. Twist-Disc: over a discrete type `B`, its own opposite, the twist of `C` is `C`, as a displayed
   type (`ComprehensionCategory.OverCat.twist_disc`). -/
def proposition35 :
    (∀ {Γ : Cat.{u, u}} {B : ICatLax.{u, u}.Ty Γ},
      ICatLax.{u, u}.Ty (Γ ▹ Bᵒᵖ) → IProf.{u, u, u}.Ty (Γ ▹ B)) ×'
    (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {B : ICatLax.{u, u}.Ty Γ}
      (C : ICatLax.{u, u}.Ty (Γ ▹ Bᵒᵖ)), (twist C)⦃𝐪(σ, B)⦄ = twist (C⦃𝐪(σ, Bᵒᵖ)⦄)) ×'
    (∀ {Γ : Cat.{u, u}} (B C : ICatLax.{u, u}.Ty Γ), twist (C⦃𝐩 (Bᵒᵖ)⦄) = (catToDisp C)⦃𝐩 B⦄) ×'
    (∀ {Γ : Cat.{u, u}} (B : IDisc.{u, u}.Ty Γ) (C : ICatLax.{u, u}.Ty (Γ ▹ DiscreteModel.op B)),
      twist (B := B.toFunctor) C = catToDisp C) :=
  ⟨twist, pull_twist, twist_weak, twist_disc⟩

/-- **Proposition 37**: `⟦Γ ▹ b : A ▹ a : A ▸ f : Hom_A(ā, b)⟧ ≅ ⟦Γ⟧ ⊳ ⟦A⟧^→`, under which the
projection onto `⟦Γ ▹ b : A ▹ a : A⟧` is fibrewise `⟨cod, dom⟩`.

1. The context extended by the twist of the Hom-type is `⟦Γ⟧ ⊳ ⟦A⟧^→`, the extension by the arrow
   categories of the values of `A` (`ComprehensionCategory.OverCat.twistHomIso`).
2. Under this isomorphism, the projection onto `⟦Γ ▹ b : A ▹ a : A⟧` is fibrewise `⟨cod, dom⟩`
   (`ComprehensionCategory.OverCat.twistHomIso_hom_codDom`). -/
def proposition37 :
    (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
      ((Γ ▹ A ▹ A⦃𝐩 A⦄) ▹ twist (homFunctor A) : Cat.{u, u}) ≅ Γ ▹ arrowTy A) ×'
    (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
      (twistHomIso A).hom ≫ codDom A = 𝐩 (twist (homFunctor A))) :=
  ⟨twistHomIso, twistHomIso_hom_codDom⟩

/-! ## Section 4: Twisted Type Theory -/

/-- **Example 38**: `Γ ▹ a : A ⊢ Hom_A(ā, a) Ty_d` is derivable: the twist of the Hom-type,
substituted along the diagonal. -/
theorem example38 {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ) :
    twistedHom A = (twist (homFunctor A))⦃diag A⦄ :=
  twistedHom_eq A

/-- **Proposition 39** (Hom-Intro): `Γ ⊢ Refl_a₀ :ᵈ Hom_A(ā₀, a₀)`, stable under substitution.

1. Hom-Intro: a term `Refl_a₀` of the displayed type `Hom_A(ā₀, a₀)`, the twist of the Hom-type
   substituted by `a₀` for both variables (`ComprehensionCategory.OverCat.reflAt`).
2. `Refl_a₀` is stable under substitution (`ComprehensionCategory.OverCat.reflAt_pull`). -/
def proposition39 :
    (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
      Tm(Γ, ((twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄)⦃a₀.sec⦄)) ×'
    (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
      (reflAt a₀)⦃σ⦄ = reflAt a₀⦃σ⦄) :=
  ⟨reflAt, reflAt_pull⟩

/-- **Proposition 40** (Hom-Elim): Hom-Elim and Hom-Comp: the context `Γ ▹ b : A ▹ᵈ f : Hom_A(ā₀,
b)` of the motive, the substitution `[a₀/b, Refl_a₀/f]`, the eliminator `j`, its computation rule,
and its stability under substitution.

1. The context `Γ ▹ b : A ▹ᵈ f : Hom_A(ā₀, b)` of the motive
   (`ComprehensionCategory.OverCat.homElimCtx`).
2. The substitution `[a₀/b, Refl_a₀/f]` (`ComprehensionCategory.OverCat.homElimR`).
3. Hom-Elim: the eliminator `j`, from the terms of `D[a₀/b, Refl_a₀/f]` to those of `D`
   (`ComprehensionCategory.OverCat.homElim`).
4. Hom-Comp: `j(Refl_a₀, d) ≡ d` (`ComprehensionCategory.OverCat.homComp`).
5. The eliminator is stable under substitution (`ComprehensionCategory.OverCat.homElim_pull`). -/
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

/-- **Proposition 41**: `app : Tm_d(Γ, Ā → B) ≅ Tm(Γ ▹ a : A, B) : λ`, naturally in `Γ`, with `Ā →
B` the twist of the function type, substituted by the codes of `B` and `A`.

1. `Ā → B` (`ComprehensionCategory.OverCat.funTwist`) is the twist of the function type in context
   `Γ ▹ X : U ▹ Y : Uᵒᵖ`, substituted by the codes of `B` and `A`.
2. `app : Tm_d(Γ, Ā → B) ≅ Tm(Γ ▹ a : A, B) : λ` (`ComprehensionCategory.OverCat.funTwistEquiv`).
3. `Ā → B` is stable under substitution (`ComprehensionCategory.OverCat.funTwist_pull`).
4. `app` is natural in `Γ` (`ComprehensionCategory.OverCat.funTwistEquiv_pull`). -/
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

/-- **Proposition 42**: `⟨fst, snd⟩ : Tm(Γ, (Σ_{a:A} B)ᵒᵖ) ≅ Σ_{x : Tm(Γ, Aᵒᵖ)} Tm_d(Γ, Bᵒᵖ[x̄/a]) :
pair`, from an isomorphism of contexts, naturally in `Γ`.

1. `⟨fst, snd⟩ : Tm(Γ, (Σ_{a:A} B)ᵒᵖ) ≅ Σ_{x : Tm(Γ, Aᵒᵖ)} Tm_d(Γ, Bᵒᵖ[x̄/a]) : pair`
   (`ComprehensionCategory.OverCat.opSigmaEquiv`).
2. It comes from the isomorphism of contexts `⟦Γ ▹ a : Aᵒᵖ ▸ b : Bᵒᵖ[ā/a]⟧ ≅ ⟦Γ⟧ ⊳ ⟦(Σ_{a:A} B)ᵒᵖ⟧`
   (`ComprehensionCategory.OverCat.opSigmaIso`).
3. `fst` is stable under substitution (`ComprehensionCategory.OverCat.opFst_pull`).
4. `snd` is stable under substitution (`ComprehensionCategory.OverCat.opSnd_pull`). -/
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

/-- **Corollary 44** (Soundness of TTT): the category model of TTT₀ validates all the rules of TTT,
by the propositions above, in the contexts `Cat.{v + 1, v + 1}`.

1. The Lift and ◇-Swap rules (`Paper.proposition13`).
2. Universes (`Paper.proposition14`).
3. Σ-types, with Lift-Σ (`Paper.proposition16`).
4. Π-types (`Paper.proposition19`).
5. Opposite types, with Lift-op (`Paper.proposition20`).
6. Hom-types, with Lift-Hom (`Paper.proposition22`).
7. Twisted types (`Paper.proposition35`).
8. Hom-Intro (`Paper.proposition39`).
9. Hom-Elim and Hom-Comp (`Paper.proposition40`).
10. Twisted function types (`Paper.proposition41`).
11. Opposites of Σ-types (`Paper.proposition42`). -/
def corollary44 :
    type_of% @proposition13.{v + 1} ×'
    type_of% @proposition14.{v} ×'
    type_of% @proposition16.{v + 1} ×'
    type_of% @proposition19.{v + 1} ×'
    type_of% @proposition20.{v + 1} ×'
    type_of% @proposition22.{v + 1} ×'
    type_of% @proposition35.{v + 1} ×'
    type_of% @proposition39.{v + 1} ×'
    type_of% @proposition40.{v + 1} ×'
    type_of% @proposition41.{v} ×'
    type_of% @proposition42.{v + 1} :=
  ⟨proposition13, proposition14, proposition16, proposition19, proposition20, proposition22,
    proposition35, proposition39, proposition40, proposition41, proposition42⟩

/-! ## Section 5: applications -/

/-- **Proposition 45**: directed univalence, `Tm_s(Γ, Hom_U(A, B)) ≅ Tm(Γ, A → B)`, and its twisted
version, naturally in `Γ`.

1. Directed univalence: `Tm_s(Γ, Hom_U(A, B)) ≅ Tm(Γ, A → B)`, for `A` contravariant and `B`
   discrete, here from the function types to the Hom-types
   (`ComprehensionCategory.OverCat.dunivTmEquiv`).
2. It is natural in `Γ` (`ComprehensionCategory.OverCat.dunivTmEquiv_pull`).
3. Its twisted version: `Tm_d(Γ, Hom_U(Ā, B)) ≅ Tm_d(Γ, Ā → B)`, for `A` covariant and `B`
   discrete (`ComprehensionCategory.OverCat.twistedDunivEquiv`).
4. It is natural in `Γ` (`ComprehensionCategory.OverCat.twistedDunivEquiv_pull`). -/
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

/-- **Proposition 46**: for types `A` and `B` in the empty context and functions `F, G : A → B`, the
terms `a : A ⊢ t :ᵈ Hom_B(F̄a, Ga)` are the natural transformations `⟦F⟧ ⟶ ⟦G⟧`. -/
def proposition46 {A B : Cat.{u, u}} (F G : A ⥤ B) :
    Tm(A, twistedHomAt (B := constTy A B) (Tm.ofConst F) (Tm.ofConst G)) ≃ (F ⟶ G) :=
  natHomEquiv F G

/-- **Proposition 47**: for a type `A` in the empty context and copresheaves `F, G : A → U_s`, the
terms `a : A ▹ x : Fa ⊢ θ : Ga` are the natural transformations `⟦F⟧ ⟶ ⟦G⟧`. -/
def proposition47 {A : Cat.{v + 1, v + 1}} (F G : Tm(emptyCtx, copresheafTy emptyCtx A)) :
    Tm(emptyCtx ▹ CatModel.constTy emptyCtx A ▹ app F, (app G)⦃𝐩 (app F)⦄) ≃
      ((appDisc F).toFunctor ⟶ (appDisc G).toFunctor) :=
  natPiEquiv F G

/-- **Lemma 48**: for a type `A : U` in the empty context, a context `Γ` and terms `Γ ⊢ F : A → U_s`
and `Γ ⊢ a₀ : A`, `Tm(Γ ▹ b : A ▹ᵈ f : Hom_A(ā₀, b), Fb) ≅ Tm(Γ, Fa₀)`. -/
def lemma48 {Γ : Cat.{v + 1, v + 1}} {A : Cat.{v + 1, v + 1}} (F : Tm(Γ, copresheafTy Γ A))
    (a₀ : Tm(Γ, CatModel.constTy Γ A)) :
    Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄) ≃ Tm(Γ, appAt F a₀) :=
  ComprehensionCategory.OverCat.yonedaEquiv F a₀

/-- **Corollary 49** (Weak Yoneda): for a category `A`, a copresheaf `F : A → Set` and an object `a₀
∈ A`, the natural transformations `hom_A(a₀, -) → F` are the elements of `F a₀`. -/
def corollary49 {A : Cat.{v, v}} (a₀ : A) (F : A ⥤ Type v) :
    (coyoneda.obj (Opposite.op a₀) ⟶ F) ≃ F.obj a₀ :=
  yonedaCorollary a₀ F

/-! ## Appendix A: straightening and unstraightening for D2SFibs -/

/-- **Proposition 50**: for `C : A ⊳ Bᵒᵖ → Cat`, the projection `π₂ : A ⊳ B ▶ C → A ⊳ B` is a
D2SFib. -/
abbrev proposition50 {A : Type u₁} [Category.{v₁} A] {B : A ⥤ Cat.{v₂, u₂}}
    (C : (∫ (B ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) :
    DoubleDisplayed.SplitD2SFib (DoubleDisplayed.D2SFib.Straightening.Unstraightening C) :=
  DoubleDisplayed.D2SFib.Straightening.Unstraightening.instSplitD2SFib C

/-- **Proposition 51**: unstraightening extends to a functor `Φ : [A ⊳ Bᵒᵖ, Cat] → D2SFib(A, B)`;
here over all indexed categories at once. -/
def proposition51 :
    DoubleDisplayed.DDFunctor Opfibration.Straightening.unstraightenStr
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  DoubleDisplayed.D2SFib.Straightening.unstraighten

/-- **Lemma 52**: `α_! β^* f = (B(α)β)^* α_! f`, the interchange of the pushforward and pullback
on morphisms. -/
theorem lemma52 {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A} [SplitOpfib B]
    {C : DoubleDisplayed.{v₃, u₃} B} [DoubleDisplayed.SplitD2SFib C] {a a' : A} (α : a ⟶ a')
    {b b' : B.Ob a} (β : b ⟶[𝟙 a] b') {c c' : C.Fiber b'} (f : c ⟶ c') :
    DoubleDisplayed.D2SFib.pushMap α (DoubleDisplayed.D2SFib.pullMap β f) =
      DoubleDisplayed.D2SFib.pullMap (B.pushMap α β) (DoubleDisplayed.D2SFib.pushMap α f) :=
  DoubleDisplayed.D2SFib.pushMap_pullMap α β f

/-- **Proposition 53**: for a D2SFib `q`, taking the fibre at each `(a, b)` gives a functor `Ψ(q) :
A ⊳ Bᵒᵖ → Cat`, the straightening of `q`, with `(α, β)` sent to `β^* ∘ α_!`. -/
def proposition53 {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A} [SplitOpfib B]
    (C : DoubleDisplayed.{v₃, u₃} B) [DoubleDisplayed.SplitD2SFib C] :
    Bᵒᵖ.Total ⥤ Cat.{v₃, u₃} :=
  DoubleDisplayed.D2SFib.Straightening.straightenObj C

/-- **Proposition 54**: straightening extends to a functor `Ψ : D2SFib(A, B) → [A ⊳ Bᵒᵖ, Cat]`; here
over all split opfibrations at once. -/
def proposition54 :
    DoubleDisplayed.DDFunctor Opfibration.Straightening.straightenStr
      DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  DoubleDisplayed.D2SFib.Straightening.straighten

section Appendix

open DoubleDisplayed.D2SFib.Straightening in
/-- **Proposition 55**: straightening and unstraightening induce an equivalence `Φ : [A ⊳ Bᵒᵖ, Cat]
≃ D2SFib(A, B) : Ψ`, by the unit and the counit, inverse maps of D2SFibs.

1. The unit `P ≅ Ψ(Φ(P))`, by identity functors (`DoubleDisplayed.D2SFib.Straightening.unitApp`).
2. The counit `Φ(Ψ(E)) ⟶ E`, a map of D2SFibs over the counit of `ICatStr ≃ SplitOpfibStr`
   (`DoubleDisplayed.D2SFib.Straightening.counitHom`).
3. Its inverse `ε`, a map of D2SFibs over the inverse of that counit
   (`DoubleDisplayed.D2SFib.Straightening.counitInv`).
4. The counit followed by its inverse is the identity
   (`DoubleDisplayed.D2SFib.Straightening.counitHom_comp_counitInv`).
5. The inverse followed by the counit is the identity
   (`DoubleDisplayed.D2SFib.Straightening.counitInv_comp_counitHom`). -/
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
