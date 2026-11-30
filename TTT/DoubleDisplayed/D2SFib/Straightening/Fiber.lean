import DoubleDisplayed.D2SFib.Straightening.Equivalence
import Tactic.KernelTactic

/-!
# Straightening–unstraightening for D2SFibs, over one indexed category

The equivalence `straighteningEquiv` between dependent profunctors and D2SFibs lies over the
equivalence `ICatStr ≃ SplitOpfibStr`, whose unit at `F : A ⥤ Cat` is the identity of
`F = straightenObj (∫ F)`. So it restricts to the fibres over `F` and `∫ F`: the category of
dependent profunctors over `F`, the functors `(∫ (F ⋙ opFunctor')).Total ⥤ Cat` with natural
transformations, is equivalent to the category `D2SFibCat (∫ F)` of D2SFibs over `∫ F`
(`fiberEquiv`). Its functors are the unstraightening (`unstraightenFiber`) and the straightening
(`straightenFiber`), and its unit and counit are those of `straighteningEquiv` (the unit
adjointified, for the triangle identity, which is only propositional).

The fibres of `∫ F` are those of `F`, and its counit `∫ (straightenObj (∫ F)) ⟶ ∫ F` is the
identity, but only definitionally, through the rules: the components of the counit of
`straighteningEquiv`, stated over `counitStrHom`, are checked in the kernel to be morphisms of
`D2SFibCat (∫ F)`.
-/

universe v₃ u₃ v₂ u₂ v₁ u₁

namespace DoubleDisplayed.D2SFib.Straightening

open CategoryTheory Displayed DoubleDisplayed D2SFib

open scoped Displayed DoubleDisplayed Displayed.Opfibration.Straightening

open Displayed (ICatStr StrictTrans)
open Displayed.Opfibration.Straightening (counitStrHom counitStrInv)

variable {A : Type u₁} [Category.{v₁} A] (F : A ⥤ Cat.{v₂, u₂})

/-- The components of a composite of natural transformations, at a variable object: at the objects
of the form `⟨a, F α b⟩` of the hom-types of `Unstraightening P`, the rules unfold the two sides
into terms that are not compared. -/
theorem tmor_comp {X Y Z : (∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}} (κ : X ⟶ Y) (κ' : Y ⟶ Z)
    {x : (∫ (F ⋙ opFunctor')).Total} {c c' : X.obj x} (θ : c ⟶ c') :
    Str.tmor (A := Cat.of A) (u := 𝟙 (Cat.of A)) (τ := StrictTrans.id F) (P := X) (P' := Z)
        (κ ≫ κ') θ =
      Str.tmor (A := Cat.of A) (u := 𝟙 (Cat.of A)) (τ := StrictTrans.id F) (P := Y) (P' := Z) κ'
        (Str.tmor (A := Cat.of A) (u := 𝟙 (Cat.of A)) (τ := StrictTrans.id F) (P := X) (P' := Y)
          κ θ) :=
  rfl

/-- **The unstraightening of the dependent profunctors over `F`**, a functor into the category
of D2SFibs over `∫ F`: a natural transformation `κ` goes to the map of D2SFibs given by its
components. -/
def unstraightenFiber :
    ((∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) ⥤ D2SFibCat.{v₃, u₃} (∫ F) where
  obj P := ⟨Unstraightening P⟩
  map {P P'} κ := unstraightenStrMap (A := Cat.of A) (u := 𝟙 (Cat.of A)) (τ := StrictTrans.id F)
    (P := P) (P' := P') κ
  map_id _ := rfl
  map_comp κ κ' := D2SFibMap.ext (DDFunctor.ext (fun _ => rfl) fun θ =>
    heq_of_eq (tmor_comp F κ κ' θ))

/-- **The straightening of the D2SFibs over `∫ F`**, a functor into the category of dependent
profunctors over `F`: a map of D2SFibs goes to the natural transformation of its fiber
functors. -/
def straightenFiber :
    D2SFibCat.{v₃, u₃} (∫ F) ⥤ ((∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) where
  obj E := straightenObj E.C
  map Φ := straightenStrMap Φ
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `∫ F`, as a split opfibration over `Cat.of A`. -/
abbrev intOb : SplitOpfibOb.{v₂, u₂} (Cat.of A) :=
  { toDisplayed := ∫ F, splitOpfib := Opfibration.Straightening.unstraightenSplitOpfib F }

/-- The unit at `P`, the identity of the fibres `P ⟨a, x⟩` of `Unstraightening P`. -/
def unitFiberIso :
    𝟭 ((∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) ≅ unstraightenFiber F ⋙ straightenFiber F :=
  NatIso.ofComponents (fun P => unitApp P) fun _ => by kernel_rfl'

/-- The counit at `E`, `d2sHomEquiv⁻¹` on morphisms, and its inverse `d2sHomEquiv`. -/
def counitFiberApp (E : D2SFibCat.{v₃, u₃} (∫ F)) :
    (straightenFiber F ⋙ unstraightenFiber F).obj E ≅ E where
  hom := by kernel_exact counitHom (B := (intOb F)) E
  inv := by kernel_exact counitInv (B := (intOb F)) E
  hom_inv_id := by kernel_exact eq_of_heq (counitHom_comp_counitInv
    (B := (intOb F)) E)
  inv_hom_id := by kernel_exact eq_of_heq (counitInv_comp_counitHom
    (B := (intOb F)) E)

/-- The counit, natural by `counitHom_naturality`. -/
def counitFiberIso : straightenFiber F ⋙ unstraightenFiber F ≅ 𝟭 (D2SFibCat.{v₃, u₃} (∫ F)) :=
  NatIso.ofComponents (fun E => counitFiberApp F E) fun Φ => by
    kernel_exact eq_of_heq (counitHom_naturality
      (B := (intOb F)) (B' := (intOb F))
      (H := OpcartesianFunctor.id (∫ F)) Φ)

/-- **Straightening–unstraightening for D2SFibs over `F`**: the dependent profunctors over `F` are
equivalent to the D2SFibs over `∫ F`, by unstraightening, with inverse the straightening and
counit `counitFiberIso`. Its unit is `unitFiberIso`, adjointified by `Equivalence.mk`. -/
def fiberEquiv : ((∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) ≌ D2SFibCat.{v₃, u₃} (∫ F) :=
  CategoryTheory.Equivalence.mk (unstraightenFiber F) (straightenFiber F) (unitFiberIso F)
    (counitFiberIso F)

end DoubleDisplayed.D2SFib.Straightening
