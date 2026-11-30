import DoubleDisplayed.Fibration
import DoubleDisplayed.Total
import Displayed.Fibration.Basic

/-!
# Fibred equivalences of doubly displayed categories

The analogue one level up of the fibred equivalences of `Displayed/Fibration/Basic.lean`
(`Displayed.FibredEquivalence`): for `C` over `B` and `D` over `B'`, a fibred equivalence over an
equivalence `e : B ≃ B'` (`FibredEquivalenceOver e C D`) is an equivalence over `e`
(`EquivalenceOver e C D`) whose functor and inverse preserve cartesian morphisms
(`DDFunctor.PreservesCartesian`, for the cartesian morphisms `IsDDCartesian` of
`DoubleDisplayed/Fibration.lean`).

Every equivalence over the identity of `B` is fibred (`EquivalenceOver.fibred`), as every
equivalence over `A` of displayed categories is (`Displayed.VertEquivalence.fibred`). This is
deduced from the latter through the uncurried form `C.overTotal`, displayed over the total category
of `B`:

* `θ` is cartesian in `C` exactly when it is cartesian in `C.overTotal`
  (`IsDDCartesian.overTotal`, `IsDDCartesian.ofOverTotal`), the morphisms `g₀` of `B` being those
  of its total category;
* an equivalence over the identity of `B` is an equivalence over `B.Total` of the categories
  displayed over it (`EquivalenceOver.overTotal`), with the same functors, unit and counit. The
  heterogeneous laws of `EquivalenceOver` are equations there, since the unit and counit of the
  identity equivalence are identities.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

open CategoryTheory Displayed

open scoped Displayed

namespace DoubleDisplayed

open scoped DoubleDisplayed

variable {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A}

/-! ## Cartesian morphisms over the total category -/

section OverTotal

variable {C : DoubleDisplayed.{v₃, u₃} B} {a a' : A} {f : a ⟶ a'} {b : B.Ob a} {b' : B.Ob a'}
  {g : b ⟶[f] b'} {c : C.Ob b} {c' : C.Ob b'} {θ : c ⟶[[g]] c'}

/-- A cartesian morphism of `C` is cartesian in `C.overTotal`, over `⟨f, g⟩`. -/
def IsDDCartesian.overTotal (H : IsDDCartesian θ) :
    IsCartesian (D := C.overTotal) (f := (⟨f, g⟩ : B.tot b ⟶ B.tot b')) θ where
  lift G _ χ := H.lift G.fiber χ
  lift_fac G _ χ := H.lift_fac G.fiber χ
  lift_uniq ψ hψ := H.lift_uniq ψ hψ

/-- A morphism of `C` cartesian in `C.overTotal`, over `⟨f, g⟩`, is cartesian in `C`. -/
def IsDDCartesian.ofOverTotal
    (H : IsCartesian (D := C.overTotal) (f := (⟨f, g⟩ : B.tot b ⟶ B.tot b')) θ) :
    IsDDCartesian θ where
  lift {_ f₀ b₀} g₀ _ χ := H.lift (⟨f₀, g₀⟩ : B.tot b₀ ⟶ B.tot b) χ
  lift_fac {_ f₀ b₀} g₀ _ χ := H.lift_fac (⟨f₀, g₀⟩ : B.tot b₀ ⟶ B.tot b) χ
  lift_uniq {_ f₀ b₀ g₀ _ _} ψ hψ := H.lift_uniq (g := (⟨f₀, g₀⟩ : B.tot b₀ ⟶ B.tot b)) ψ hψ

end OverTotal

/-! ## Functors preserving cartesian morphisms -/

/-- A doubly displayed functor *preserves cartesian morphisms* if it sends cartesian morphisms to
cartesian morphisms; since `IsDDCartesian` is data, this is a function on the factorizations. The
analogue of `Displayed.DispFunctor.PreservesCartesian`. -/
abbrev DDFunctor.PreservesCartesian {A' : Type u₄} [Category.{v₄} A'] {B' : Displayed.{v₅, u₅} A'}
    {u : A ⥤ A'} {H : DispFunctor u B B'} {C : DoubleDisplayed.{v₃, u₃} B}
    {C' : DoubleDisplayed.{v₆, u₆} B'} (F : DDFunctor H C C') : Type _ :=
  ∀ {a a' : A} {f : a ⟶ a'} {b : B.Ob a} {b' : B.Ob a'} {g : b ⟶[f] b'} {c : C.Ob b}
    {c' : C.Ob b'} {θ : c ⟶[[g]] c'}, IsDDCartesian θ → IsDDCartesian (F.map θ)

/-! ## Fibred equivalences -/

section Fibred

variable {B' : Displayed.{v₄, u₄} A} (e : Displayed.VertEquivalence B B')

/-- **A fibred equivalence over an equivalence `e : B ≃ B'`** between `C` over `B` and `D` over
`B'`: an equivalence over `e` whose functor and inverse preserve cartesian morphisms, an
equivalence of fibred categories. Every equivalence over the identity of `B` is one
(`EquivalenceOver.fibred`). -/
structure FibredEquivalenceOver (C : DoubleDisplayed.{v₃, u₃} B)
    (D : DoubleDisplayed.{v₆, u₆} B') extends EquivalenceOver e C D where
  /-- The functor preserves cartesian morphisms. -/
  functorCartesian : functor.PreservesCartesian
  /-- The inverse preserves cartesian morphisms. -/
  inverseCartesian : inverse.PreservesCartesian

end Fibred

namespace EquivalenceOver

variable {C : DoubleDisplayed.{v₃, u₃} B} {D : DoubleDisplayed.{v₆, u₆} B}
  (E : EquivalenceOver (Displayed.VertEquivalence.refl B) C D)

/-- **An equivalence over the identity of `B` is an equivalence over `B.Total`** of the categories
displayed over it, with the same functors, unit and counit. -/
def overTotal : Displayed.VertEquivalence C.overTotal D.overTotal where
  functor :=
    { obj := fun c => E.functor.obj c
      map := fun θ => E.functor.map θ }
  inverse :=
    { obj := fun d => E.inverse.obj d
      map := fun θ => E.inverse.map θ }
  unitIso := Displayed.VertNatIso.ofComponents
    (fun c =>
      { hom := E.unitHom c
        inv := E.unitInv c
        hom_inv_id := eq_of_heq (E.unitHom_unitInv c)
        inv_hom_id := eq_of_heq (E.unitInv_unitHom c) })
    (fun θ => eq_of_heq (E.unitHom_naturality θ))
  counitIso := Displayed.VertNatIso.ofComponents
    (fun d =>
      { hom := E.counitHom d
        inv := E.counitInv d
        hom_inv_id := eq_of_heq (E.counitHom_counitInv d)
        inv_hom_id := eq_of_heq (E.counitInv_counitHom d) })
    (fun θ => eq_of_heq (E.counitHom_naturality θ))

/-- **The functor of an equivalence over the identity of `B` preserves cartesian morphisms**, as
that of the equivalence over `B.Total` (`Displayed.VertEquivalence.isCartesianMap`). -/
def isCartesianMap : E.functor.PreservesCartesian := fun H =>
  IsDDCartesian.ofOverTotal (E.overTotal.isCartesianMap H.overTotal)

/-- **The inverse of an equivalence over the identity of `B` preserves cartesian morphisms**, as
the functor of the inverse equivalence over `B.Total`. -/
def isCartesianInverseMap : E.inverse.PreservesCartesian := fun H =>
  IsDDCartesian.ofOverTotal (E.overTotal.symm.isCartesianMap H.overTotal)

/-- **Every equivalence over the identity of `B` is fibred**: its functor and its inverse preserve
cartesian morphisms. -/
def fibred : FibredEquivalenceOver (Displayed.VertEquivalence.refl B) C D where
  toEquivalenceOver := E
  functorCartesian := E.isCartesianMap
  inverseCartesian := E.isCartesianInverseMap

end EquivalenceOver

end DoubleDisplayed
