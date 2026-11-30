import ComprehensionCategory.Model.OverCat.Shared.HomIntro
import Displayed.Opfibration.RAlgebra
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Hom-elimination

For a type `A` of the category model in context `Γ` and a term `a₀` of `A`, the category model
validates the elimination and computation rules of the Hom-types based at `a₀`:

```
     Γ ⊢ A type      Γ ⊢ a₀ : A
     Γ ▹ b : A ▹ f : Homₐ(ā₀, b) ⊢ D type
     Γ ⊢ d : D[a₀/b, refl_a₀/f]
  ------------------------------------------- Hom-Elim
     Γ ▹ b : A ▹ f : Homₐ(ā₀, b) ⊢ j(f, d) : D

     Γ ⊢ j(refl_a₀, d) ≡ d : D[a₀/b, refl_a₀/f]          Hom-Comp
```

The basepoint is a term `a₀ : Tm(Γ, A)`, as in the paper, and the context and the substitutions
of the rules are those of the internal language, built from the comprehension structures:

* `(a₀⦃𝐩 A⦄).sec : Γ ▹ b : A ⟶ Γ ▹ b : A ▹ a : A` is the substitution `[a₀/a]`, the
  section of `a₀` weakened to `Γ ▹ A`. It is `(γ, b) ↦ (γ, b, a₀ γ)`.
* The type `Γ ▹ b : A ⊢ Homₐ(ā₀, b)` is the twist of the Hom-type `Γ ▹ b : A ▹ a : A ⊢ Homₐ(ā, b)`
  (`Shared/Twist`, `Shared/HomIntro`) substituted along it. The context `homElimCtx a₀` that it
  extends, in the displayed model, is obtained as in the paper by substituting `a₀` in the
  isomorphism `twistHomIso : Γ ▹ b : A ▹ a : A ▹ f : Homₐ(ā, b) ≅ Γ ▹ A^→` (`Shared/TwistHom`): it
  is the pullback of the fibrewise `⟨cod, dom⟩ : Γ ▹ A^→ ⟶ Γ ▹ A ▹ A` along `[a₀/a]`
  (`homElimCtx_isPullback`), the substitution square of `[a₀/a]` pasted with `twistHomIso`, through
  `homElimArrow a₀ : (γ, b, f) ↦ (γ, f)`. So its objects are the tuples `(γ, b, f : a₀ γ ⟶ b)`, and
  its morphisms the tuples `(θ, β, e)` with `e` a proof of `A θ f ≫ β = a₀ θ ≫ f'`, the commutative
  square of their image in `Γ ▹ A^→`, a morphism of arrows with components `a₀ θ` and `β`
  (`homElimCtx_w`). That is, it is **the category `a₀/A`** of the paper, which is defined on its own
  (`Coslice A a₀`), with objects `(γ, b, f)` and morphisms `(θ, β)` making the square commute
  (`Coslice.Hom.w`), so that its fibre over `γ` is the coslice `a₀ γ / A γ`
  (`homElimCtxIso : homElimCtx a₀ ≅ a₀/A`, by functors that re-bracket the tuples, inverse in the
  kernel). Its projections are `homElimCod a₀` to `Γ ▹ A`, that of the Hom-type, and `homElimRet a₀`
  to `Γ`, that of `a₀/A`, which is `homElimCod a₀ ≫ 𝐩 A` by `rfl`.
* The substitution `[a₀/b, refl_a₀/f]` is `r = homElimR a₀ = consSec a₀.sec (reflAt a₀)`, the
  extension of the section of `a₀` by the term `Γ ⊢ refl_a₀ : Homₐ(ā₀, a₀)` of Hom-Intro
  (`reflAt`, `Shared/HomIntro`), whose type is the Hom-type above substituted along the section of
  `a₀`. It is `γ ↦ (γ, a₀ γ, 𝟙)`, and in `Γ ▹ A^→` the section `γ ↦ (γ, 𝟙 (a₀ γ))` of Hom-Intro
  (`homElimR_homElimArrow`). So the premise `d : D[a₀/b, refl_a₀/f]` is a term of
  `D⦃homElimR a₀⦄`.

These compute by the rules of `OverCat/Cat/TermRules`: the first component of `a₀.sec γ` is `γ`
(`Tm.sec_obj_fst`, `Tm.sec_map_base`), and the section of a substituted term is that of the
reindexed section (`Tm.pull_sec`). So the values `a₀ γ : A γ`, those of the section
`Tm.toSection a₀`, need no transport, the objects and morphisms of `homElimCtx a₀` are the tuples
above by `rfl`, as they are through `twistHomIso`, and `homElimCtx a₀⦃σ⦄` is the category of the
reindexed section.

The Hom-type based at `a₀` is stable under substitution: along `𝐪(σ, A)`, it is that of `A⦃σ⦄`
based at `a₀⦃σ⦄` (`homElimTy_pull`). This holds by `rfl` in the kernel, but it is slow to find out,
and the elaborator times out: they first compare the arguments of the two substitutions, which
differ. It is proved from an equation of substitutions, checked componentwise (`q_sec_weak`), and
is a rule, oriented towards the Hom-type of the substituted term and declared after the
composition of substitutions, with the same head. So the context extended by the substituted
Hom-type is `homElimCtx a₀⦃σ⦄`, and the morphisms `𝐪` of the comprehension structures into
`homElimCtx a₀` have it as domain.

## The proof, through the AWFS

As in the paper, Hom-Elim is the chosen lift of the comma AWFS on `Cat`, the AWFS of split
opfibrations (`CategoryTheory.TwoCategory.Cat.splitOpfibAWFS`,
`CategoryTheory.TwoCategory.AWFS.lift`):

* `r` is a left adjoint right inverse, hence an `L`-coalgebra (`Arr.Lari.toLCoalg`). As in the
  paper, this is shown on `a₀/A` (`cosliceLari`): the functor `r : Γ ⥤ a₀/A`,
  `γ ↦ (γ, a₀ γ, 𝟙)` (`cosliceR`), has as right adjoint the forgetful functor `F : a₀/A ⥤ Γ`,
  `(γ, b, f) ↦ γ` (`cosliceRet`), with identity unit and counit `ε : F ≫ r ⟶ 𝟙` with components
  `(𝟙, f) : (γ, a₀ γ, 𝟙) ⟶ (γ, b, f)` (`cosliceCounit`). Its naturality is the square
  `A θ f ≫ β = a₀ θ ≫ f'` of the morphisms of `a₀/A`, and the triangle identities hold
  componentwise by `rfl`. The substitution `r` is `r : Γ ⥤ a₀/A` across the isomorphism `e` of
  the context with `a₀/A` (`homElimR_homElimCtxIso`), so the LARI moves across it
  (`homElimLari`): its right adjoint is `e ≫ F` (`homElimRet`), its counit `e ◁ ε ▷ e⁻¹`
  (`homElimCounit`), and its triangle identities are those of `a₀/A` whiskered by `e⁻¹` and `e`.
  These are well typed in the kernel, where `homElimR a₀ ≫ e = r` and `e⁻¹ ≫ e = 𝟙` hold by
  unfolding.
* `D` is a type of the category model, so `∫ D` is a split opfibration, and its projection `𝐩 D`
  an `R`-algebra (`Displayed.ralg`).
* `homElim D d` is the chosen lift of the square `(d ≫ 𝐪(r, D), 𝟙) : r ⟶ 𝐩 D` (`homElimSq`). The
  lower triangle makes it a term of `D`, and the upper one is Hom-Comp
  (`homComp : (homElim D d)⦃homElimR a₀⦄ = d`).

## Stability under substitution

For `σ : Δ ⟶ Γ`, the substitution `σ⁺ : homElimCtx a₀⦃σ⦄ ⟶ homElimCtx a₀`, `(δ, b, f) ↦ (σ δ, b, f)`
(`homElimCtxMap`), is the morphism `𝐪(𝐪(σ, A), Homₐ(ā₀, b))` of the comprehension structures, whose
domain is `homElimCtx a₀⦃σ⦄` by the rule `homElimTy_pull`. It commutes with `r`, with the
projections and with the counits, all by `rfl`. So `(σ, σ⁺)` is a morphism of LARIs
(`homElimLariHom`), hence of `L`-coalgebras, and `𝐪(σ⁺, D)` preserves the chosen lifts, a morphism
of `R`-algebras (`homElimAlgHom`). The square of the substituted premise `d⦃σ⦄`, whose type
`D⦃homElimR a₀⦄⦃σ⦄` is `D⦃σ⁺⦄⦃homElimR a₀⦃σ⦄⦄` by `rfl`, is the reindexing of that of `d`
(`homElimSq_pull`), and by the functoriality of the chosen lifts (`AWFS.coalgHom_comp_lift_eq`) and
the uniqueness of substitutions of terms,

```
  j(f, d)⦃σ⁺⦄ = j(f, d⦃σ⦄)          (homElim_pull)
```

with the motive `D⦃σ⁺⦄`, and no transport.
-/

universe u

namespace ComprehensionCategory.OverCat

open CategoryTheory Bicategory Displayed Displayed.Opfibration.Straightening OverCat.CatModel
  TwoCategory

open scoped Displayed

variable {Γ : Cat.{u, u}}

section Elim

variable {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A))

/-! ## The context of Hom-elimination -/

/-- **The context `Γ ▹ b : A ▹ f : Homₐ(ā₀, b)`**, the category `a₀/A` of the paper, extended in the
displayed model by the twist of the Hom-type substituted along `[a₀/a]`. Its objects are the tuples
`((γ, b), f)` with `f : a₀ γ ⟶ b` in `A γ`, and its morphisms `((θ, β), e)` the tuples of
`θ : γ ⟶ γ'`, `β : A θ b ⟶ b'` and a proof `e` of `A θ f ≫ β = a₀ θ ≫ f'`. -/
abbrev homElimCtx : Cat.{u, u} :=
  Γ ▹ A ▹ (twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄

/-- The codomain `homElimCtx a₀ ⟶ Γ ▹ A`, `(γ, b, f) ↦ (γ, b)`: the projection of the Hom-type. -/
def homElimCod : homElimCtx a₀ ⟶ Γ ▹ A :=
  𝐩 ((twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄)

/-- **The context of Hom-elimination in `Γ ▹ A^→`**, `(γ, b, f) ↦ (γ, f : a₀ γ ⟶ b)`: the
substitution `𝐪([a₀/a], Homₐ(ā, b))` into the context of the twisted Hom-type, followed by
`twistHomIso`. -/
def homElimArrow : homElimCtx a₀ ⟶ Γ ▹ arrowTy A :=
  𝐪((a₀⦃𝐩 A⦄).sec, twist (homFunctor A)) ≫ (twistHomIso A).hom

/-- **Substituting `a₀` in `twistHomIso`**: the context `Γ ▹ b : A ▹ f : Homₐ(ā₀, b)` is the
pullback of the fibrewise `⟨cod, dom⟩ : Γ ▹ A^→ ⟶ Γ ▹ b : A ▹ a : A` along `[a₀/a]`, the category
`a₀/A` of the arrows of the `A γ` out of `a₀ γ`: the substitution square of `[a₀/a]`, pasted with
`twistHomIso`, which lies over `Γ ▹ b : A ▹ a : A`. -/
theorem homElimCtx_isPullback :
    IsPullback (homElimArrow a₀) (homElimCod a₀) (codDom A) (a₀⦃𝐩 A⦄).sec := by
  have := (isPullback_q _ (a₀⦃𝐩 A⦄).sec (twist (homFunctor A))).paste_horiz
    (IsPullback.of_horiz_isIso (fst := (twistHomIso A).hom) (g := 𝟙 _)
      ⟨(twistHomIso_hom_codDom A).trans (Category.comp_id _).symm⟩)
  rwa [Category.comp_id] at this

/-- **The morphisms of `a₀/A`**: a morphism `(θ, β) : (γ, b, f) ⟶ (γ', b', f')` of the context
makes the square `A θ f ≫ β = a₀ θ ≫ f'` commute, as its image in `Γ ▹ A^→` is a morphism of
arrows from `A θ f` to `f'`, with components `a₀ θ` and `β`. -/
theorem homElimCtx_w {p p' : homElimCtx a₀} (K : p ⟶ p') :
    @CategoryStruct.comp (A.obj p'.1.1) _ _ _ _ ((A.map K.base.base).toFunctor.map p.2)
        K.base.fiber =
      @CategoryStruct.comp (A.obj p'.1.1) _ _ _ _ ((Tm.toSection a₀).map K.base.base) p'.2 := by
  kernel_exact ((homElimArrow a₀).toFunctor.map K).fiber.w.symm

/-! ## The category `a₀/A` -/

variable (A) in
/-- **An object `(γ, b, f)` of the category `a₀/A`**: a point `γ` of `Γ` and an arrow
`f : a₀ γ ⟶ b` of `A γ`. -/
structure Coslice (a₀ : Tm(Γ, A)) where
  /-- The point `γ` of `Γ`. -/
  γ : Γ
  /-- The codomain `b`, an object of `A γ`. -/
  b : A.obj γ
  /-- The arrow `f : a₀ γ ⟶ b`. -/
  f : (Tm.toSection a₀).obj γ ⟶ b

namespace Coslice

variable {a₀}

/-- **A morphism `(θ, β) : (γ, b, f) ⟶ (γ', b', f')` of `a₀/A`**: `θ : γ ⟶ γ'` and
`β : A θ b ⟶ b'` with `A θ f ≫ β = a₀ θ ≫ f'`. -/
structure Hom (p p' : Coslice A a₀) where
  /-- The morphism `θ : γ ⟶ γ'` of `Γ`. -/
  base : p.γ ⟶ p'.γ
  /-- The morphism `β : A θ b ⟶ b'` of `A γ'`. -/
  fiber : (A.map base).toFunctor.obj p.b ⟶ p'.b
  /-- The square `A θ f ≫ β = a₀ θ ≫ f'`. -/
  w : @CategoryStruct.comp (A.obj p'.γ) _ _ _ _ ((A.map base).toFunctor.map p.f) fiber =
    @CategoryStruct.comp (A.obj p'.γ) _ _ _ _ ((Tm.toSection a₀).map base) p'.f

/-- Morphisms of `a₀/A` with the same components are equal. -/
@[ext]
theorem Hom.ext {p p' : Coslice A a₀} {k k' : Hom p p'} (hb : k.base = k'.base)
    (hf : k.fiber ≍ k'.fiber) : k = k' := by
  obtain ⟨b, f, _⟩ := k
  obtain ⟨b', f', _⟩ := k'
  dsimp only at hb
  subst hb
  cases eq_of_heq hf
  rfl

/-- The identity `(𝟙, 𝟙)` of `a₀/A`, whose square is the identity law of `a₀`. -/
def Hom.id (p : Coslice A a₀) : Hom p p :=
  ⟨𝟙 p.γ, 𝟙 p.b, by
    rw [(Tm.toSection a₀).map_id]
    rfl⟩

/-- The composite `(θ, β) ≫ (θ', β') = (θ ≫ θ', A θ' β ≫ β')`, as in the total category `Γ ▹ A`,
whose square is pasted from the two squares and the composition law of `a₀`. -/
def Hom.comp {p p' p'' : Coslice A a₀} (k : Hom p p') (k' : Hom p' p'') : Hom p p'' :=
  ⟨k.base ≫ k'.base,
    ((A.map k'.base).toFunctor.map k.fiber ≫ k'.fiber :
      (A.map k'.base).toFunctor.obj ((A.map k.base).toFunctor.obj p.b) ⟶ p''.b), by
    refine (congrArg (fun x => (A.map k'.base).toFunctor.map x ≫ k'.fiber) k.w).trans ?_
    rw [(Tm.toSection a₀).map_comp]
    exact congrArg (fun x => (A.map k'.base).toFunctor.map ((Tm.toSection a₀).map k.base) ≫ x)
      k'.w⟩

/-- **The category `a₀/A`**, whose laws are those of `Γ ▹ A`, by `rfl`. -/
instance : Category (Coslice A a₀) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext rfl HEq.rfl
  comp_id _ := Hom.ext rfl HEq.rfl
  assoc _ _ _ := Hom.ext rfl HEq.rfl

end Coslice

/-- The context of Hom-elimination to `a₀/A`, `(γ, b, f) ↦ (γ, b, f)`, with the square of a
morphism that of its image in `Γ ▹ A^→` (`homElimCtx_w`). -/
def toCoslice : homElimCtx a₀ ⥤ Coslice A a₀ where
  obj p := ⟨p.1.1, p.1.2, p.2⟩
  map K := ⟨K.base.base, K.base.fiber, homElimCtx_w a₀ K⟩
  map_id _ := by kernel_rfl'
  map_comp _ _ := by kernel_rfl'

/-- `a₀/A` to the context of Hom-elimination, `(γ, b, f) ↦ (γ, b, f)`. -/
def ofCoslice : Coslice A a₀ ⥤ homElimCtx a₀ where
  obj q := ⟨⟨q.γ, q.b⟩, q.f⟩
  map k := ⟨⟨k.base, k.fiber⟩, ⟨⟨by kernel_exact k.w⟩⟩⟩
  map_id _ := by kernel_rfl'
  map_comp _ _ := by kernel_rfl'

/-- **The context `Γ ▹ b : A ▹ f : Homₐ(ā₀, b)` is the category `a₀/A`**, as in the paper,
substituting `a₀` in `twistHomIso` (`homElimCtx_isPullback`, `homElimCtx_w`). The two functors
only re-bracket the tuples `(γ, b, f)` and `(θ, β, e)`, and are inverse in the kernel. -/
def homElimCtxIso : homElimCtx a₀ ≅ Cat.of (Coslice A a₀) where
  hom := (toCoslice a₀).toCatHom
  inv := (ofCoslice a₀).toCatHom
  hom_inv_id := by kernel_rfl'
  inv_hom_id := by kernel_rfl'

/-- The codomain `a₀/A ⥤ Γ ▹ A`, `(γ, b, f) ↦ (γ, b)`. -/
def cosliceCodFunctor : Coslice A a₀ ⥤ (Γ ▹ A : Cat.{u, u}) where
  obj p := ⟨p.γ, p.b⟩
  map k := ⟨k.base, k.fiber⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The codomain `a₀/A ⟶ Γ ▹ A`, as a morphism of contexts. -/
abbrev cosliceCod : Cat.of (Coslice A a₀) ⟶ Γ ▹ A :=
  (cosliceCodFunctor a₀).toCatHom

/-- **The isomorphism of the context of Hom-elimination with `a₀/A` is over `Γ ▹ A`.** -/
theorem homElimCtxIso_hom_cosliceCod :
    (homElimCtxIso a₀).hom ≫ cosliceCod a₀ = homElimCod a₀ := by
  kernel_rfl'

/-! ## The LARI of `a₀/A` -/

/-- **The functor `r : Γ ⥤ a₀/A`**, `γ ↦ (γ, a₀ γ, 𝟙)`, and `θ ↦ (θ, a₀ θ)`. -/
def cosliceR : Γ ⥤ Coslice A a₀ where
  obj γ := ⟨γ, (Tm.toSection a₀).obj γ, 𝟙 _⟩
  map θ := ⟨θ, (Tm.toSection a₀).map θ, rfl⟩
  map_id γ := Coslice.Hom.ext rfl (heq_of_eq ((Tm.toSection a₀).map_id γ))
  map_comp θ θ' := Coslice.Hom.ext rfl (heq_of_eq ((Tm.toSection a₀).map_comp θ θ'))

/-- **The forgetful functor `F : a₀/A ⥤ Γ`**, `(γ, b, f) ↦ γ`, the right adjoint of `r`. -/
def cosliceRet : Coslice A a₀ ⥤ Γ where
  obj p := p.γ
  map k := k.base

/-- The component at `p = (γ, b, f)` of the counit, `(𝟙, f) : (γ, a₀ γ, 𝟙) ⟶ p`. Its square
`A 𝟙 (𝟙 (a₀ γ)) ≫ f = a₀ 𝟙 ≫ f` is the identity law of `a₀`. -/
def cosliceCounitApp (p : Coslice A a₀) : (cosliceRet a₀ ⋙ cosliceR a₀).obj p ⟶ p :=
  ⟨𝟙 p.γ, p.f, by
    change _ = (Tm.toSection a₀).map (𝟙 p.γ) ≫ _
    rw [(Tm.toSection a₀).map_id]
    rfl⟩

/-- **The counit `ε : F ≫ r ⟶ 𝟙`**, with components `(𝟙, f) : (γ, a₀ γ, 𝟙) ⟶ (γ, b, f)`. It is
natural by the square `A θ f ≫ β = a₀ θ ≫ f'` of the morphisms of `a₀/A`. -/
def cosliceCounit : cosliceRet a₀ ⋙ cosliceR a₀ ⟶ 𝟭 (Coslice A a₀) where
  app := cosliceCounitApp a₀
  naturality _ _ k := Coslice.Hom.ext rfl (heq_of_eq k.w.symm)

/-- `r : Γ ⥤ a₀/A`, as an arrow of `Cat`. -/
abbrev cosliceRArr : Arr Cat.{u, u} :=
  ⟨Γ, Cat.of (Coslice A a₀), (cosliceR a₀).toCatHom⟩

/-- **`r : Γ ⥤ a₀/A` is a LARI**, `r ⊣ F` with identity unit, `F ∘ r = 𝟙`, and counit `ε`. The
triangle identities hold componentwise by `rfl`. -/
def cosliceLari : (cosliceRArr a₀).Lari where
  toRetraction := ⟨(cosliceRet a₀).toCatHom, rfl⟩
  counit := ⟨cosliceCounit a₀⟩
  hom_whiskerLeft_counit := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))
  counit_whiskerRight_r := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))

/-! ## The LARI of the context of Hom-elimination -/

/-- **The substitution `r = [a₀/b, refl_a₀/f] : Γ ⟶ homElimCtx a₀`**: the extension of the section
of `a₀` by the term `refl_a₀` of Hom-Intro. It is `γ ↦ (γ, a₀ γ, 𝟙)`. -/
def homElimR : Γ ⟶ homElimCtx a₀ :=
  consSec a₀.sec (reflAt a₀)

/-- **`r` is the section `γ ↦ (γ, 𝟙 (a₀ γ))` of `Γ ▹ A^→` of Hom-Intro**, through
`twistHomIso`. -/
theorem homElimR_homElimArrow : homElimR a₀ ≫ homElimArrow a₀ = (idArrow a₀).sec := by
  kernel_rfl'

/-- **`r` is `r : Γ ⥤ a₀/A`**, across the isomorphism of the context with `a₀/A`. -/
theorem homElimR_homElimCtxIso : homElimR a₀ ≫ (homElimCtxIso a₀).hom = (cosliceR a₀).toCatHom := by
  kernel_rfl'

/-- **The projection `F : homElimCtx a₀ ⟶ Γ`**, `(γ, b, f) ↦ γ`, the right adjoint of `r`: that of
`a₀/A`, across the isomorphism. It is the composite `homElimCod a₀ ≫ 𝐩 A` of the projections of
the comprehension structures, by `rfl`. -/
def homElimRet : homElimCtx a₀ ⟶ Γ :=
  (homElimCtxIso a₀).hom ≫ (cosliceRet a₀).toCatHom

/-- `r` followed by the codomain is the section of `a₀`. -/
theorem homElimR_homElimCod : homElimR a₀ ≫ homElimCod a₀ = a₀.sec :=
  consSec_proj a₀.sec (reflAt a₀)

/-- `r ≫ F = 𝟙`. -/
theorem homElimR_homElimRet : homElimR a₀ ≫ homElimRet a₀ = 𝟙 Γ :=
  rfl

/-- **The counit `ε : F ≫ r ⟶ 𝟙`** of the context of Hom-elimination: that of `a₀/A`, across the
isomorphism, `e ◁ ε ▷ e⁻¹`. Its type is that of the counit of `a₀/A` whiskered, in the kernel, as
`r ≫ e = r` and `e⁻¹ ≫ e = 𝟙` hold by unfolding. Its components are `(𝟙, f)`. -/
def homElimCounit : homElimRet a₀ ≫ homElimR a₀ ⟶ 𝟙 (homElimCtx a₀) := by
  kernel_exact (homElimCtxIso a₀).hom ◁ (cosliceLari a₀).counit ▷ (homElimCtxIso a₀).inv

/-- `r`, as an arrow of `Cat`. -/
abbrev homElimRArr : Arr Cat.{u, u} :=
  ⟨Γ, homElimCtx a₀, homElimR a₀⟩

/-- **`r` is a LARI**, `r ⊣ F` with identity unit and counit `ε`: the LARI of `a₀/A`, across the
isomorphism. Its triangle identities are those of `a₀/A`, whiskered by the isomorphism. -/
def homElimLari : (homElimRArr a₀).Lari where
  toRetraction := ⟨homElimRet a₀, homElimR_homElimRet a₀⟩
  counit := homElimCounit a₀
  hom_whiskerLeft_counit := by
    kernel_exact congrArg (· ▷ (homElimCtxIso a₀).inv) (cosliceLari a₀).hom_whiskerLeft_counit
  counit_whiskerRight_r := by
    kernel_exact congrArg ((homElimCtxIso a₀).hom ◁ ·) (cosliceLari a₀).counit_whiskerRight_r

/-! ## Hom-elimination and Hom-computation -/

variable {a₀} (D : ICatLax.{u, u}.Ty (homElimCtx a₀))

/-- The square `(d ≫ 𝐪(r, D), 𝟙) : r ⟶ 𝐩 D` of a term `d` of `D⦃r⦄`. -/
def homElimSq (d : Tm(Γ, D⦃homElimR a₀⦄)) : homElimRArr a₀ ⟶ (∫ D).πArr :=
  ⟨d.sec ≫ 𝐪(homElimR a₀, D), 𝟙 (homElimCtx a₀), by
    kernel_exact congrArg (· ≫ homElimR a₀) d.sec_proj⟩

/-- **Hom-elimination**: the term `j(f, d)` of `D` in context `Γ ▹ b : A ▹ f : Homₐ(ā₀, b)`, the
chosen lift of the square `(d ≫ 𝐪(r, D), 𝟙)` of the AWFS on `Cat` from the coalgebra of the LARI
`r` to the algebra of the split opfibration `∫ D`. -/
def homElim (d : Tm(Γ, D⦃homElimR a₀⦄)) : Tm(homElimCtx a₀, D) where
  sec := AWFS.lift (A := Cat.splitOpfibAWFS) (homElimLari a₀).toLCoalg (∫ D).ralg (homElimSq D d)
  sec_proj := AWFS.lift_comp_hom (A := Cat.splitOpfibAWFS) (homElimLari a₀).toLCoalg (∫ D).ralg
    (homElimSq D d)

/-- **Hom-computation**: `j(refl_a₀, d) ≡ d`, the upper triangle of the chosen lift. -/
theorem homComp (d : Tm(Γ, D⦃homElimR a₀⦄)) : (homElim D d)⦃homElimR a₀⦄ = d :=
  (Tm.pull_unique (homElimR a₀) (homElim D d) d
    (AWFS.hom_comp_lift (A := Cat.splitOpfibAWFS) (homElimLari a₀).toLCoalg (∫ D).ralg
      (homElimSq D d)).symm).symm

end Elim

/-! ## Stability under substitution -/

section Pull

variable {Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A))

/-- The substitution `[a₀/a]` is natural in the context: both composites are
`(δ, b) ↦ (σ δ, b, a₀ (σ δ))`. -/
theorem q_sec_weak :
    𝐪(σ, A) ≫ (a₀⦃𝐩 A⦄).sec = (a₀⦃σ⦄⦃𝐩 (A⦃σ⦄)⦄).sec ≫ 𝐪(𝐪(σ, A), A⦃𝐩 A⦄) :=
  Cat.Hom.ext (Functor.hext (fun _ => by kernel_rfl') fun _ _ _ => by kernel_rfl')

/-- The twist of the Hom-type is stable under substitution, by the rule `pull_twist` and the
stability of the Hom-type (`pull_hom`). -/
theorem pull_twist_homFunctor :
    (twist (homFunctor A))⦃𝐪(𝐪(σ, A), A⦃𝐩 A⦄)⦄ = twist (homFunctor (A⦃σ⦄)) := by
  kernel_rfl'

/-- **The Hom-type `Homₐ(ā₀, b)` is stable under substitution**: along `𝐪(σ, A)`, it is that of
`A⦃σ⦄` based at `a₀⦃σ⦄`, by the naturality of `[a₀/a]` (`q_sec_weak`) and the stability of the
twist of the Hom-type (`pull_twist_homFunctor`). The kernel checks the two types to be equal by
`rfl` too, but slowly: it first compares `𝐪(σ, A)` with `[a₀/a]`, which differ. It is a rule, so
that the context extended by the substituted Hom-type is `homElimCtx a₀⦃σ⦄`. -/
@[rewrite_rule]
theorem homElimTy_pull :
    ((twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄)⦃𝐪(σ, A)⦄ =
      (twist (homFunctor (A⦃σ⦄)))⦃(a₀⦃σ⦄⦃𝐩 (A⦃σ⦄)⦄).sec⦄ := by
  kernel_exact (congrArg (fun τ => (twist (homFunctor A))⦃τ⦄) (q_sec_weak σ a₀)).trans
    (congrArg (fun T => T⦃(a₀⦃σ⦄⦃𝐩 (A⦃σ⦄)⦄).sec⦄) (pull_twist_homFunctor σ))

/-- **The substitution `σ⁺ : homElimCtx a₀⦃σ⦄ ⟶ homElimCtx a₀`**, the morphism
`𝐪(𝐪(σ, A), Homₐ(ā₀, b))` of the comprehension structures, whose domain is `homElimCtx a₀⦃σ⦄` by
the rule `homElimTy_pull`. It is `(δ, b, f) ↦ (σ δ, b, f)`. -/
def homElimCtxMap : homElimCtx a₀⦃σ⦄ ⟶ homElimCtx a₀ :=
  𝐪(𝐪(σ, A), (twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄)

/-- The substitution commutes with `r`. -/
theorem homElimR_homElimCtxMap : σ ≫ homElimR a₀ = homElimR a₀⦃σ⦄ ≫ homElimCtxMap σ a₀ := by
  kernel_rfl'

/-- The substitution commutes with the projections. -/
theorem homElimCtxMap_homElimRet : homElimCtxMap σ a₀ ≫ homElimRet a₀ = homElimRet a₀⦃σ⦄ ≫ σ := by
  kernel_rfl'

/-- The substitution commutes with the codomains. -/
theorem homElimCtxMap_homElimCod :
    homElimCtxMap σ a₀ ≫ homElimCod a₀ = homElimCod a₀⦃σ⦄ ≫ 𝐪(σ, A) := by
  kernel_rfl'

/-- The square `(σ, σ⁺) : r' ⟶ r` of `Arr Cat`, from the functor `r` of `a₀⦃σ⦄` to that of
`a₀`. -/
def homElimRArrMap : homElimRArr a₀⦃σ⦄ ⟶ homElimRArr a₀ :=
  ⟨σ, homElimCtxMap σ a₀, homElimR_homElimCtxMap σ a₀⟩

/-- **The substitution is a morphism of LARIs**: it commutes with `r`, with the projections `F`
and with the counits `ε`. -/
def homElimLariHom : (homElimLari a₀⦃σ⦄).Hom (homElimLari a₀) where
  toPreHom := ⟨homElimRArrMap σ a₀, homElimCtxMap_homElimRet σ a₀⟩
  counit_comm := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => by kernel_rfl'))

variable {σ a₀} (D : ICatLax.{u, u}.Ty (homElimCtx a₀))

variable (σ) in
/-- **The reindexing of the motive `D` along `σ⁺` is a morphism of `R`-algebras**: its total
functor `𝐪(σ⁺, D)` preserves the chosen lifts. -/
def homElimAlgHom : (∫ (D⦃homElimCtxMap σ a₀⦄)).ralg ⟶ (∫ D).ralg :=
  (StrictTrans.unstraighten (u := (homElimCtxMap σ a₀).toFunctor)
    (StrictTrans.id ((homElimCtxMap σ a₀).toFunctor ⋙ D))).ralgHom

/-- The morphism of `R`-algebras is `𝐪(σ⁺, D)` on the total categories. -/
theorem homElimAlgHom_left : (homElimAlgHom σ D).hom.left = 𝐪(homElimCtxMap σ a₀, D) := by
  kernel_rfl'

variable (σ) in
/-- The square of the substituted premise `d⦃σ⦄`, whose type `D⦃r⦄⦃σ⦄` is `D⦃σ⁺⦄⦃r'⦄` by `rfl`,
is the reindexing of the square of `d`. -/
theorem homElimSq_pull (d : Tm(Γ, D⦃homElimR a₀⦄)) :
    (homElimLariHom σ a₀).toLCoalgHom.hom ≫ homElimSq D d =
      homElimSq (D⦃homElimCtxMap σ a₀⦄) d⦃σ⦄ ≫ (homElimAlgHom σ D).hom := by
  refine Arr.Hom.ext ?_ (by kernel_rfl')
  kernel_exact (congrArg (· ≫ 𝐪(homElimR a₀, D)) (Tm.pull_sec_q σ d)).symm

variable (σ) in
/-- **Hom-elimination is stable under substitution**: substituted along `σ⁺`, the term `j(f, d)`
is that of the substituted motive `D⦃σ⁺⦄` and premise `d⦃σ⦄`. -/
theorem homElim_pull (d : Tm(Γ, D⦃homElimR a₀⦄)) :
    (homElim D d)⦃homElimCtxMap σ a₀⦄ = homElim (D⦃homElimCtxMap σ a₀⦄) d⦃σ⦄ := by
  refine (Tm.pull_unique (homElimCtxMap σ a₀) (homElim D d) _ ?_).symm
  kernel_exact (AWFS.coalgHom_comp_lift_eq (A := Cat.splitOpfibAWFS) (homElimLari a₀).toLCoalg
    (∫ D).ralg (homElimSq D d) (homElimLariHom σ a₀).toLCoalgHom (homElimAlgHom σ D)
    (homElimSq (D⦃homElimCtxMap σ a₀⦄) d⦃σ⦄) (homElimSq_pull σ D d)).symm

end Pull

end ComprehensionCategory.OverCat
