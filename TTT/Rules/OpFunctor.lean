import Rules.Functor
import CategoryTheory.Opposite.OpFunctor

/-!
# The functor laws on the strictly involutive opposite as rewrite rules

For a functor `F : Op' C ⥤ B`, the morphisms `a ⟶ a'` of the opposite `Op' C` are the morphisms
`a' ⟶ a` of `C`, and `F.mapOp f` applies `F` to a morphism `f` of `C`. Its functor laws are rules:
`F.mapOp (𝟙 a) ↦ 𝟙 (F.obj a)` and `F.mapOp (f ≫ g) ↦ F.mapOp g ≫ F.mapOp f`, for `𝟙` and `≫`
those of `C`.

They are keyed on `Functor.mapOp` rather than on `Functor.map`: as rules on `Functor.map`, they
also fire on functors out of the categories on `PUnit`, such as `discrete' PUnit`, which are their
own opposites definitionally, by eta, and there they shadow the rules of `Rules.Functor`.
-/

namespace CategoryTheory.Functor

variable {C : Type*} [Category C] {B : Type*} [Category B] (F : Op' C ⥤ B)

/-- `F.mapOp (𝟙 a) ↦ 𝟙 (F.obj a)`. -/
@[rewrite_rule]
theorem mapOp_id (a : C) : F.mapOp (𝟙 a) = 𝟙 (F.obj a) :=
  -- Stated for a variable `e`, on which no rule fires, then applied to the identity of `C`.
  have key : ∀ e : @Quiver.Hom (Op' C) _ a a, e = 𝟙 a → F.map e = 𝟙 (F.obj a) :=
    fun _ h => h ▸ F.map_id a
  key (@CategoryStruct.id C _ a) rfl

/-- `F.mapOp (f ≫ g) ↦ F.mapOp g ≫ F.mapOp f`. -/
@[rewrite_rule]
theorem mapOp_comp {a a' a'' : C} (f : a ⟶ a') (g : a' ⟶ a'') :
    F.mapOp (f ≫ g) = F.mapOp g ≫ F.mapOp f :=
  have key : ∀ e : @Quiver.Hom (Op' C) _ a'' a, e = (g ≫ f : @Quiver.Hom (Op' C) _ a'' a) →
      F.map e = F.map (X := a'') (Y := a') g ≫ F.map (X := a') (Y := a) f :=
    fun _ h => h ▸ F.map_comp (X := a'') (Y := a') (Z := a) g f
  key (@CategoryStruct.comp C _ a a' a'' f g) rfl

end CategoryTheory.Functor
