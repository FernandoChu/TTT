import ComprehensionCategory.Model.OverCat.Maps.CatOpToDisplayed
import ComprehensionCategory.Model.OverCat.Maps.CatToDisplayed
import ComprehensionCategory.Model.OverCat.Maps.DiscreteToCat

/-!
# Maps between the models over `Cat`

Maps of comprehension categories between the models over `Cat`, and their preservation of type
formers, one file per pair of models.

* `DiscreteToCat`: forgetting the discreteness is a strict map from the discrete model to the
  category model, which preserves the Σ-types and the opposite types strictly, by `rfl`, and
  keeps the sections of terms, commuting with their substitution.
* `CatToDisplayed`: a type `C` of the category model is a type `catToDisp C` of the displayed
  model, the straightening of `∫ C`, and this is a strict map, since unstraightening undoes
  straightening on the nose. Its terms are those of `C` (Lift-Intro and Lift-Elim, `tmEquiv`). It
  preserves Σ-types strictly, but propositionally: the counit of straightening–unstraightening at
  the composite of `∫ A` and `∫ B` casts along the functoriality of `B`, and so is the identity.
* `CatOpToDisplayed`: the same for the contravariant category model, `catOpToDisp C`.
-/

universe u

open CategoryTheory Displayed ComprehensionCategory OverCat

/-! ## Main results -/

/-- **Forgetting the discreteness is a strict map of comprehension categories** from the discrete
model to the category model. -/
recall ComprehensionCategory.OverCat.forgetComprehensionMap :
    StrictComprehensionMap (𝟭 Cat.{u, u}) IDisc.{u, u, u, u} ICatLax.{u, u, u, u}

/-- **It preserves Σ-types strictly.** -/
recall ComprehensionCategory.OverCat.forgetComprehensionMap_preservesSigma :
    forgetComprehensionMap.{u}.PreservesSigma

/-- **It preserves opposite types strictly.** -/
recall ComprehensionCategory.OverCat.forgetComprehensionMap_obj_op {Γ : Cat.{u, u}}
    (A : IDisc.{u, u}.Ty Γ) :
    forgetComprehensionMap.toPre.obj (DiscreteModel.op A) =
      CatModel.op (forgetComprehensionMap.toPre.obj A)

/-- **The inclusion of the category model into the displayed model is a strict map of
comprehension categories.** -/
recall ComprehensionCategory.OverCat.catToDispComprehensionMap :
    StrictComprehensionMap (𝟭 Cat.{u, u}) ICatLax.{u, u, u, u}
      IProf.{u, u, u}

/-- **Lift-Intro and Lift-Elim**: the terms of `C` are those of `catToDisp C`. -/
recall ComprehensionCategory.OverCat.tmEquivCatToDisp {Γ : Cat.{u, u}}
    (C : ICatLax.{u, u}.Ty Γ) : Tm(Γ, C) ≃ Tm(Γ, catToDisp C)

/-- **It preserves Σ-types strictly**, propositionally. -/
recall ComprehensionCategory.OverCat.catToDispComprehensionMap_preservesSigma :
    catToDispComprehensionMap.{u}.PreservesSigma

/-- **The inclusion of the contravariant category model into the displayed model is a strict map of
comprehension categories**, preserving Σ-types strictly. -/
recall ComprehensionCategory.OverCat.catOpToDispComprehensionMap :
    StrictComprehensionMap (𝟭 Cat.{u, u}) ICatOpLax.{u, u, u, u}
      IProf.{u, u, u}

recall ComprehensionCategory.OverCat.catOpToDispComprehensionMap_preservesSigma :
    catOpToDispComprehensionMap.{u}.PreservesSigma
