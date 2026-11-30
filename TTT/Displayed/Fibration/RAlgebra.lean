import Displayed.Fibration.CartesianFunctor
import Displayed.Opfibration.RAlgebra
import TwoCategory.Factorization.SplitFib.AWFS
import TwoCategory.Factorization.SplitOpfib.Cat

/-!
# Split fibrations are algebras of the dual comma AWFS on `Cat`

The dual of `Opfibration/RAlgebra`. The dual comma AWFS
(`TwoCategory.Factorization.SplitFib.AWFS`), on `Cat.{u, u}`, factors a functor `π : T ⥤ E` through
the comma category `E/π = Comma (𝟭 E) π` of the triples `(e, x, f : e ⟶ π x)`. An action of its
2-monad `R'` on `π` is a functor `E/π ⥤ T` over `E`, which pulls `x` back along `f`.

## The algebra of a split fibration

For a split fibration `D` over `E` (both with objects and morphisms in `Type u`), the projection
`π : D.Total ⥤ E` (`πArr`) is an `R'`-algebra (`ralg`), with action
```
  (e, x, f) ↦ pull f x                                                      (actObj)
  (α, β) : (e, x, f) ⟶ (e', x', f')  ↦  factor ≫ clift α (pull f' x')       (actMap)
```
where `factor : pull f x ⟶ pull (α ≫ f') x'` is the factorization of `clift f x ≫ β` through
`clift (α ≫ f') x'`. The equation `α ≫ f' = f ≫ β` of the comma morphism is only propositional, so
`clift f x ≫ β`, which lies over `f ≫ β`, is transported to `α ≫ f'` (`castBase`). The image of
`(α, β)` is characterized by `actMap (α, β) ≫ clift f' x' = clift f x ≫ β` up to this transport
(`actMap_comp_clift`), and morphisms into `pull f x` are determined by their composites with
`clift f x` (`actObj_hom_ext`), which proves the functor laws and the associativity law. The unit
law holds by `rfl`, checked in the kernel.

The `R'`-algebra structures on `π` (`Fibration.RAlgStr`) are the actions satisfying the unit and
associativity laws. A split fibration structure on `D` is determined by its `R'`-algebra structure
(`Fibration.SplitFib.toRAlgStr_injective`): the chosen pullback of `y` along `f` is the action at
`(a, y, f)`, and the chosen lift its action at `(f, 𝟙) : (a, y, f) ⟶ (a', y, 𝟙)`. Every
`R'`-algebra structure on `π` comes from a split fibration, which gives an equivalence
(`Fibration.splitFibEquiv`, `Fibration/RAlgebraEquiv`).

## Cartesian functors

A cartesian functor `H` over `u` (`CartesianFunctor`), sending chosen lifts to chosen lifts, is a
morphism of `R'`-algebras `(H, u) : π_D ⟶ π_{D'}` (`Fibration.CartesianFunctor.ralgHom`).

The names are those of `Opfibration/RAlgebra`, in the namespace `Displayed.Fibration`.
-/

universe u

open CategoryTheory TwoCategory

namespace Displayed.Fibration

open scoped Displayed

variable {E : Cat.{u, u}} (D : Displayed.{u, u} E) [SplitFib D]

/-! ## The algebra of a split fibration -/

/-- The action on objects: `(e, x, f : e ⟶ π x) ↦ pull f x`. -/
def actObj (c : Comma (𝟭 E) D.π) : D.Total :=
  ⟨c.left, D.pull c.hom c.right.2⟩

/-- The action on morphisms: `(α, β) : (e, x, f) ⟶ (e', x', f')` goes to the morphism over `α`
from `pull f x` to `pull f' x'`, the factorization of `clift f x ≫ β` through `clift (α ≫ f') x'`
followed by the chosen lift of `α`. -/
def actMap {c c' : Comma (𝟭 E) D.π} (φ : c ⟶ c') : actObj D c ⟶ actObj D c' :=
  ⟨φ.left, D.cartesianFactor (f := φ.left ≫ c'.hom) (D.castBase (g := φ.left ≫ c'.hom) φ.w.symm
      (D.clift c.hom c.right.2 ≫ᵈ φ.right.fiber)) ≫ᵈ D.clift φ.left (D.pull c'.hom c'.right.2)⟩

/-- The defining property of `actMap φ`: followed by `clift f' x'`, it is `clift f x ≫ β`,
transported along the equation of `φ`. -/
theorem actMap_comp_clift {c c' : Comma (𝟭 E) D.π} (φ : c ⟶ c') :
    (actMap D φ).fiber ≫ᵈ D.clift c'.hom c'.right.2 =
      D.castBase (g := φ.left ≫ c'.hom) φ.w.symm (D.clift c.hom c.right.2 ≫ᵈ φ.right.fiber) := by
  let χ := D.castBase (g := φ.left ≫ c'.hom) φ.w.symm (D.clift c.hom c.right.2 ≫ᵈ φ.right.fiber)
  kernel_exact (congrArg (D.cartesianFactor χ ≫ᵈ ·)
    (D.clift_comp φ.left c'.hom c'.right.2)).symm.trans (D.cartesianFactor_comp_clift χ)

/-- `actMap_comp_clift`, up to the transport. -/
theorem actMap_comp_clift_heq {c c' : Comma (𝟭 E) D.π} (φ : c ⟶ c') :
    (actMap D φ).fiber ≫ᵈ D.clift c'.hom c'.right.2 ≍ D.clift c.hom c.right.2 ≫ᵈ φ.right.fiber :=
  (heq_of_eq (actMap_comp_clift D φ)).trans (D.castBase_heq _ _)

/-- The action preserves identities, by the rules `clift (𝟙 _) x = 𝟙` and
`cartesianFactor (clift f x) = 𝟙`. -/
theorem actMap_id (c : Comma (𝟭 E) D.π) : actMap D (𝟙 c) = 𝟙 (actObj D c) := by
  kernel_rfl'

/-- Two morphisms into `pull f x` over the same base morphism are equal if they agree after the
chosen lift `clift f x`. -/
theorem actObj_hom_ext {c : Comma (𝟭 E) D.π} {y : D.Total} {F G : y ⟶ actObj D c}
    (hb : F.base = G.base)
    (h : F.fiber ≫ᵈ D.clift c.hom c.right.2 ≍ G.fiber ≫ᵈ D.clift c.hom c.right.2) : F = G := by
  obtain ⟨b, φ⟩ := F
  obtain ⟨b', ψ⟩ := G
  dsimp only at hb
  subst hb
  exact congrArg _ (IsCartesian.hom_ext (D.isCartesianClift c.hom c.right.2) (eq_of_heq h))

/-- The action preserves composites, by the uniqueness of factorizations through chosen lifts. -/
theorem actMap_comp {c c' c'' : Comma (𝟭 E) D.π} (φ : c ⟶ c') (ψ : c' ⟶ c'') :
    actMap D (φ ≫ ψ) = actMap D φ ≫ actMap D ψ := by
  refine actObj_hom_ext D rfl ?_
  have h₁ := comp_heq_of_heq_left φ.w.symm (actMap_comp_clift_heq D φ).symm ψ.right.fiber
  have h₂ := comp_heq_of_heq_right ψ.w.symm (actMap D φ).fiber (actMap_comp_clift_heq D ψ).symm
  kernel_exact (actMap_comp_clift_heq D (φ ≫ ψ)).trans (h₁.trans h₂)

/-- The action `E/π ⥤ D.Total` of a split fibration, `(e, x, f) ↦ pull f x`. -/
def actFunctor : Comma (𝟭 E) D.π ⥤ D.Total where
  obj := actObj D
  map := actMap D
  map_id := actMap_id D
  map_comp := actMap_comp D

/-- The action, the square `(act, 𝟙) : R' π ⟶ π` of `Arr Cat`. -/
def actHom : SplitFib.rMonad.T.obj D.πArr ⟶ D.πArr :=
  ⟨(actFunctor D).toCatHom, 𝟙 E, rfl⟩

/-- The unit law of the action: `pull (𝟙 _) x = x` and `clift (𝟙 _) x = 𝟙`. -/
theorem actHom_unit : SplitFib.rMonad.η D.πArr ≫ actHom D = 𝟙 D.πArr :=
  Arr.Hom.ext (by kernel_rfl') (by kernel_rfl')

/-- The associativity law of the action: `pull (g ≫ f) x = pull g (pull f x)`, and the
corresponding equation of morphisms, by the uniqueness of factorizations through chosen lifts. -/
theorem actHom_assoc : SplitFib.rMonad.μ D.πArr ≫ actHom D =
    SplitFib.rMonad.T.map (actHom D) ≫ actHom D := by
  refine Arr.Hom.ext (Cat.Hom.ext (Functor.hext (fun _ => rfl) fun X Y Ψ => ?_)) rfl
  let Ψ₁ := (SplitFib.rMonad.μ D.πArr).left.toFunctor.map Ψ
  let Ψ₂ := (SplitFib.rMonad.T.map (actHom D)).left.toFunctor.map Ψ
  change actMap D Ψ₁ ≍ actMap D Ψ₂
  refine heq_of_eq (actObj_hom_ext D rfl ((actMap_comp_clift_heq D Ψ₁).trans ?_))
  have h₁ := comp_heq_of_heq_right Ψ.right.w (D.clift X.hom (actObj D X.right).2)
    (actMap_comp_clift_heq D Ψ.right)
  have h₂ := comp_heq_of_heq_left Ψ.w (actMap_comp_clift_heq D Ψ₂)
    (D.clift Y.right.hom Y.right.right.2)
  have k₁ : D.clift ((SplitFib.rMonad.μ D.πArr).left.toFunctor.obj X).hom
        ((SplitFib.rMonad.μ D.πArr).left.toFunctor.obj X).right.snd ≫ᵈ Ψ₁.right.fiber ≍
      D.clift X.hom (actObj D X.right).2 ≫ᵈ
        ((actMap D Ψ.right).fiber ≫ᵈ D.clift Y.right.hom Y.right.right.2) := by
    kernel_exact h₁.symm
  have k₂ : D.clift X.hom (actObj D X.right).2 ≫ᵈ
        ((actMap D Ψ.right).fiber ≫ᵈ D.clift Y.right.hom Y.right.right.2) ≍
      (actMap D Ψ₂).fiber ≫ᵈ D.clift ((SplitFib.rMonad.μ D.πArr).left.toFunctor.obj Y).hom
        ((SplitFib.rMonad.μ D.πArr).left.toFunctor.obj Y).right.snd := by
    kernel_exact h₂.symm
  exact k₁.trans k₂

/-- **The `R'`-algebra of a split fibration**, on the projection of its total category: the
action sends `(e, x, f : e ⟶ π x)` to `pull f x`. -/
def ralg : SplitFib.RAlg Cat.{u, u} where
  obj := D.πArr
  act := actHom D
  unit := actHom_unit D
  assoc := actHom_assoc D

/-! ## Split fibrations are determined by their algebras -/

variable (E) in
/-- The `R'`-algebra structures on the projection `π : D.Total ⥤ E`: the actions `R' π ⟶ π`
satisfying the unit and associativity laws, that is the `R'`-algebras whose underlying arrow is
`π`. -/
structure RAlgStr (D : Displayed.{u, u} E) where
  /-- The action. -/
  act : SplitFib.rMonad.T.obj D.πArr ⟶ D.πArr
  unit : SplitFib.rMonad.η D.πArr ≫ act = 𝟙 D.πArr
  assoc : SplitFib.rMonad.μ D.πArr ≫ act = SplitFib.rMonad.T.map act ≫ act

variable {D} in
/-- The `R'`-algebra of an `R'`-algebra structure on the projection. -/
def RAlgStr.toRAlg (a : RAlgStr E D) : SplitFib.RAlg Cat.{u, u} :=
  ⟨D.πArr, a.act, a.unit, a.assoc⟩

omit [SplitFib D] in
/-- The `R'`-algebra structure of a split fibration structure on `D`. -/
def SplitFib.toRAlgStr (s : SplitFib D) : RAlgStr E D :=
  ⟨@actHom E D s, @actHom_unit E D s, @actHom_assoc E D s⟩

/-- The object `(a, y, f : a ⟶ a')` of `E/π`. -/
abbrev commaMk {a a' : E} (f : a ⟶ a') (y : D.Ob a') : Comma (𝟭 E) D.π :=
  ⟨a, D.tot y, f⟩

/-- The morphism `(f, 𝟙) : (a, y, f) ⟶ (a', y, 𝟙)` of `E/π`, into the unit `L' π` at `y`. -/
def commaCounitHom {a a' : E} (f : a ⟶ a') (y : D.Ob a') :
    commaMk D f y ⟶ (⟨a', D.tot y, 𝟙 a'⟩ : Comma (𝟭 E) D.π) :=
  ⟨f, 𝟙 _, rfl⟩

/-- The action sends `(f, 𝟙)` to the chosen lift `clift f y`. -/
theorem actMap_commaCounitHom_fiber {a a' : E} (f : a ⟶ a') (y : D.Ob a') :
    (actMap D (commaCounitHom D f y)).fiber = D.clift f y := by
  kernel_rfl'

omit [SplitFib D] in
/-- Split fibration structures with the same chosen pullbacks and lifts are equal. -/
theorem SplitFib.ext' : ∀ (s t : SplitFib D)
    (_ : ∀ {a a' : E} (f : a ⟶ a') (y : D.Ob a'),
      @Fib.pull _ _ D s.toPreSplitFib.toFib a a' f y =
        @Fib.pull _ _ D t.toPreSplitFib.toFib a a' f y)
    (_ : ∀ {a a' : E} (f : a ⟶ a') (y : D.Ob a'),
      @Fib.clift _ _ D s.toPreSplitFib.toFib a a' f y ≍
        @Fib.clift _ _ D t.toPreSplitFib.toFib a a' f y), s = t
  | @SplitFib.mk _ _ _ (@PreSplitFib.mk _ _ _ (Fib.mk p c h) _ _) _ _,
    @SplitFib.mk _ _ _ (@PreSplitFib.mk _ _ _ (Fib.mk p' c' h') _ _) _ _, hp, hc => by
    obtain rfl : @p = @p' := by funext a a' f y; exact hp f y
    obtain rfl : @c = @c' := by funext a a' f y; exact eq_of_heq (hc f y)
    obtain rfl : @h = @h' := Subsingleton.elim _ _
    rfl

omit [SplitFib D] in
/-- **A split fibration structure is determined by its `R'`-algebra structure**: the chosen
pullback of `y` along `f` is the action at `(a, y, f)`, and the chosen lift is the action at
`(f, 𝟙) : (a, y, f) ⟶ (a', y, 𝟙)`. -/
theorem SplitFib.toRAlgStr_injective : Function.Injective (SplitFib.toRAlgStr D) := by
  intro s t h
  have hL : @actFunctor E D s = @actFunctor E D t :=
    congrArg (fun a : RAlgStr E D => a.act.left.toFunctor) h
  refine SplitFib.ext' D s t (fun f y => ?_) (fun f y => ?_)
  · exact eq_of_heq (Sigma.ext_iff.1 (Functor.congr_obj hL (commaMk D f y))).2
  · have e := Section.fiber_hcongr (Functor.congr_obj hL (commaMk D f y)) rfl
      (Functor.hcongr_hom hL (commaCounitHom D f y))
    kernel_exact e

/-! ## Cartesian functors are morphisms of algebras -/

section CartesianFunctor

variable {D} {E' : Cat.{u, u}} {D' : Displayed.{u, u} E'} [SplitFib D'] {u : E ⟶ E'}

variable (H : CartesianFunctor u.toFunctor D D')

/-- The square `(H, u) : π_D ⟶ π_{D'}` of the total functor of a displayed functor over `u`. -/
def CartesianFunctor.πArrHom : D.πArr ⟶ D'.πArr :=
  ⟨H.toDispFunctor.total.toCatHom, u, rfl⟩

/-- **A cartesian functor is a morphism of `R'`-algebras**: its total functor commutes with the
actions, since it preserves the chosen lifts and the factorizations through them. -/
def CartesianFunctor.ralgHom : ralg D ⟶ ralg D' where
  hom := CartesianFunctor.πArrHom H
  w := by
    refine Arr.Hom.ext (Cat.Hom.ext (Functor.hext (fun _ => rfl) fun c c' φ => ?_)) rfl
    let φ' := (SplitFib.rMonad.T.map (CartesianFunctor.πArrHom H)).left.toFunctor.map φ
    change H.toDispFunctor.total.map (actMap D φ) ≍ actMap D' φ'
    refine heq_of_eq (actObj_hom_ext D' (F := H.toDispFunctor.total.map (actMap D φ))
      (G := actMap D' φ') rfl ?_)
    kernel_exact (DispFunctor.map_heq (G := H.toDispFunctor) φ.w
      (actMap_comp_clift_heq D φ)).trans (actMap_comp_clift_heq D' φ').symm

end CartesianFunctor

end Displayed.Fibration
