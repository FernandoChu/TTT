import ComprehensionCategory.Model.OverCat.Applications.NatHom
import ComprehensionCategory.Model.OverCat.Shared.FunTwist
import ComprehensionCategory.Model.OverCat.Discrete.Small

/-!
# Twisted directed univalence

The twisted form of directed univalence (`Applications/DirectedUnivalence`): for a type `A` and a
discrete type `B`, the terms of the twisted Hom-type of the universe at the codes of `A` and `B` are
those of the twisted function type,

```
  Tm_d(Γ, Hom_U(Ā, B)) ≅ Tm_d(Γ, Ā → B)
```

naturally in `Γ` (`twistedDunivEquiv`, `twistedDunivEquiv_pull`). The untwisted form, for a
contravariant type `A`, is in `Applications/DirectedUnivalence`. The two are in separate files
since `Hom_U(Ā, B)` is the twisted Hom-type of `Applications/NatHom`, which sees the rules of
`Cat/TermRules`, and under these rules the proof that the untwisted bijection is natural
(`dunivTmEquiv_pull`) times out.

## The isomorphism of the displayed categories

For `A : Γ ⥤ Cat.{v, v}` and a discrete `B : IDiscOb.{v, v} Γ` of level `v`, the two types are
straightenings of displayed categories over `Γ`:

* `Ā → B` is the twisted function type `funTwist A B` (`Shared/FunTwist`), that of `funDisp A B`;
* `Hom_U(Ā, B)` is the twisted Hom-type of the universe `U Γ` at the codes of `A` and `B`
  (`twistedHomU`, `Applications/NatHom`), that of `twistedHomUDisp A B`.

The two displayed categories are isomorphic, by two vertical functors inverse to each other
(`toTwistedHomU`, `ofTwistedHomU`):

* over `γ`, the objects of `funDisp A B` are the sections of the constant family `B γ` over `A γ`,
  that is the functors `A γ ⥤ B γ` (`funFibToFun`, `funToFunFib`), and those of
  `twistedHomUDisp A B` are the `ULift`ed functors;
* over `k : γ ⟶ γ'`, a morphism of `funDisp A B` from `s` to `t` is a vertical natural
  transformation from `x ↦ B k (s x)` to `x ↦ t (A k x)`, and a morphism of `twistedHomUDisp A B` a
  proof of `s ⋙ B k = A k ⋙ t`. Since `B γ'` is discrete, there is at most one of each, and one
  exactly when the square commutes (`funFibToFun_sq`, and the `eqToHom`s of `ofTwistedHomUApp`).

So their sections, the terms of the two types, correspond (`twistedDunivSectionEquiv`,
`twistedDunivEquiv`). The isomorphism is built directly on the displayed categories, fibrewise,
rather than by twisting the untwisted one, `dunivIso`: the function type `Y → X` of
`Shared/FunTwist` lives over the universe `U` of all types, over which it is not discrete, so
`dunivIso` does not apply to it before substituting the codes.

## Stability under substitution

Both types are stable under substitution (`funTwist_pull`, `twistedHomU_pull`): the reindexing of
`twistedHomUDisp A B` along `σ` is `twistedHomUDisp (σ ⋙ A) (σ ⋙ B)`, by `rfl` in the kernel
(`twistedHomUDisp_pull`). The bijection is natural in `Γ` (`twistedDunivEquiv_pull`): the section
of a substituted term is the reindexing of its section (`funTwistSection_pull`), and
`toTwistedHomU` commutes with reindexing (`toTwistedHomU_mapSection_pull`), since it acts
fibrewise, by the same formula for `A` and `B` and for `σ ⋙ A` and `σ ⋙ B` (`funFibToFun_pull`),
and the morphisms of `Hom_U(Ā, B)` are unique.

The bijection is computed through the sections, `twistedDunivEquiv t` being the term of the image
of the section of `t` (`twistedDunivEquiv_eq`, in the kernel): as in `Shared/FunTwist`, the
elaborator does not reduce the transport along `funTwist_eq`.
-/

universe v

namespace ComprehensionCategory.OverCat

open CategoryTheory Displayed Displayed.Opfibration.Straightening Displayed.Discrete
  Displayed.Discrete.Straightening CatModel DiscreteModel

open scoped Displayed

/-! ## The isomorphism of the displayed categories -/

section Iso

variable {Γ : Cat.{v + 1, v + 1}} {A : Γ ⥤ Cat.{v, v}} {B : IDiscOb.{v, v} Γ}

variable (A B) in
/-- The objects of `Ā → B` over `γ`: the sections of the constant family `B γ` over `A γ`. -/
abbrev FunFib (γ : Γ) :=
  PiFib (funDom Γ) ((funCod Γ)⦃𝐩 (funDom Γ)⦄) (funPt A B.toFunctor γ)

variable (A B) in
/-- **`Hom_U(Ā, B)`**: the twisted Hom-type of the universe at the codes of `A` and `B`, a type of
the displayed model. -/
abbrev twistedHomU : Straightening.IProf.{v + 1, v + 1, v + 1}.Ty Γ :=
  twistedHomAt (B := U Γ) (code A) (code B.toFunctor)

variable (A B) in
/-- The displayed category of `Hom_U(Ā, B)`. Its objects over `γ` are the `ULift`ed functors
`A γ ⥤ B γ`, and its morphisms over `k` from `e` to `e'` the proofs of `e ⋙ B k = A k ⋙ e'`. -/
abbrev twistedHomUDisp : Displayed.{v + 1, v + 1} Γ :=
  twistedHomAtDisp (B := U Γ) (Tm.toSection (code A)) (Tm.toSection (code B.toFunctor))

/-- The functor `A γ ⥤ B γ` of a section of the constant family `B γ` over `A γ`. -/
def funFibToFun {γ : Γ} (s : FunFib A B γ) : A.obj γ ⥤ B.toFunctor.obj γ where
  obj x := ULift.down (s.obj (ULift.up.{v + 1} x))
  map f := ULift.down (s.map (ULift.up.{v + 1} f))
  map_id x := congrArg ULift.down (s.map_id (ULift.up.{v + 1} x))
  map_comp f g := congrArg ULift.down (s.map_comp (ULift.up.{v + 1} f) (ULift.up.{v + 1} g))

/-- The section of the constant family `B γ` over `A γ` of a functor `A γ ⥤ B γ`. -/
def funToFunFib {γ : Γ} (H : A.obj γ ⥤ B.toFunctor.obj γ) : FunFib A B γ where
  obj x := ULift.up.{v + 1} (H.obj (ULift.down x))
  map f := ULift.up.{v + 1} (H.map (ULift.down f))

/-- A section is the section of its functor. -/
theorem funToFunFib_funFibToFun {γ : Γ} (s : FunFib A B γ) : funToFunFib (funFibToFun s) = s :=
  Section.ext (fun _ => rfl) fun _ => HEq.rfl

/-- A functor is the functor of its section, by `rfl`. -/
theorem funFibToFun_funToFunFib {γ : Γ} (H : A.obj γ ⥤ B.toFunctor.obj γ) :
    funFibToFun (A := A) (B := B) (funToFunFib H) = H :=
  rfl

/-- The morphisms of `Ā → B` are unique: their components are in the discrete categories `B γ'`. -/
theorem funDisp_hom_ext {γ γ' : Γ} {k : γ ⟶ γ'} {s : FunFib A B γ} {t : FunFib A B γ'}
    (h h' : (funDisp A B.toFunctor).Hom k s t) : h = h' :=
  funHom_ext k fun _ => @Subsingleton.elim _ (((liftDisc B).isDiscrete γ').subsingleton _ _) _ _

/-- **A morphism of `Ā → B` over `k` from `s` to `t` makes the square `s ⋙ B k = A k ⋙ t`
commute**: its components are morphisms of the discrete category `B γ'`. -/
theorem funFibToFun_sq {γ γ' : Γ} {k : γ ⟶ γ'} {s : FunFib A B γ} {t : FunFib A B γ'}
    (h : (funDisp A B.toFunctor).Hom k s t) :
    (funFibToFun s).toCatHom ≫ B.toFunctor.map k = A.map k ≫ (funFibToFun t).toCatHom := by
  have hobj : ∀ x, (B.toFunctor.map k).toFunctor.obj ((funFibToFun s).obj x) =
      (funFibToFun t).obj ((A.map k).toFunctor.obj x) := fun x =>
    congrArg ULift.down (((liftDisc B).isDiscrete γ').eq_of_hom (funAppOf k h (ULift.up x)))
  exact Cat.Hom.ext (Functor.hext hobj fun x y _ =>
    @hom_heq_of_isDiscrete _ _ (B.isDiscrete γ') _ _ _ _ (hobj x) (hobj y) _ _)

/-- The morphism of `Hom_U(Ā, B)` of a morphism of `Ā → B`: its square. It is stated for a
variable `k`, so that the kernel checks its type once. -/
def toTwistedHomUMap {γ γ' : Γ} {k : γ ⟶ γ'} {s : FunFib A B γ} {t : FunFib A B γ'}
    (h : (funDisp A B.toFunctor).Hom k s t) :
    (twistedHomUDisp A B).Hom k (ULift.up.{v + 1} (funFibToFun s).toCatHom)
      (ULift.up.{v + 1} (funFibToFun t).toCatHom) :=
  ⟨⟨congrArg ULift.up.{v + 1} (funFibToFun_sq h)⟩⟩

variable (A B) in
/-- **The vertical functor from `Ā → B` to `Hom_U(Ā, B)`**: a section of the constant family goes
to its functor, and a morphism to its square. -/
def toTwistedHomU : VertFunctor (funDisp A B.toFunctor) (twistedHomUDisp A B) where
  obj s := ULift.up.{v + 1} (funFibToFun s).toCatHom
  map h := toTwistedHomUMap h
  map_id _ := twistedHomAtDisp_hom_ext _ _
  map_comp _ _ := twistedHomAtDisp_hom_ext _ _

/-- The square `e ⋙ B k = A k ⋙ e'` of a morphism of `Hom_U(Ā, B)`, on objects. -/
theorem twistedHomU_obj_eq {γ γ' : Γ} {k : γ ⟶ γ'} {e : (twistedHomUDisp A B).Ob γ}
    {e' : (twistedHomUDisp A B).Ob γ'} (p : (twistedHomUDisp A B).Hom k e e') (x : A.obj γ) :
    (B.toFunctor.map k).toFunctor.obj ((ULift.down e).toFunctor.obj x) =
      (ULift.down e').toFunctor.obj ((A.map k).toFunctor.obj x) :=
  Functor.congr_obj (congrArg Cat.Hom.toFunctor (congrArg ULift.down p.down.down)) x

/-- The component at `x` of the morphism of `Ā → B` of a morphism of `Hom_U(Ā, B)`: the `eqToHom`
of its square at `x`, a morphism of `∫ B⦃𝐩 A⦄` over the chosen lift `(k, 𝟙)`. -/
def ofTwistedHomUApp {γ γ' : Γ} {k : γ ⟶ γ'} {e : (twistedHomUDisp A B).Ob γ}
    {e' : (twistedHomUDisp A B).Ob γ'} (p : (twistedHomUDisp A B).Hom k e e')
    (x : (CatModel.lift A).obj γ) :
    (funE A B.toFunctor).Hom ((∫ (CatModel.lift A)).totalOlift k x)
      ((funToFunFib (A := A) (B := B) (ULift.down e).toFunctor).obj x)
      ((funToFunFib (A := A) (B := B) (ULift.down e').toFunctor).obj
        (((CatModel.lift A).map k).toFunctor.obj x)) :=
  ULift.up.{v + 1} (eqToHom (twistedHomU_obj_eq p (ULift.down x)))

/-- The morphism of `Ā → B` of a morphism of `Hom_U(Ā, B)`, natural since `B γ'` is discrete. -/
def ofTwistedHomUMap {γ γ' : Γ} {k : γ ⟶ γ'} {e : (twistedHomUDisp A B).Ob γ}
    {e' : (twistedHomUDisp A B).Ob γ'} (p : (twistedHomUDisp A B).Hom k e e') :
    (funDisp A B.toFunctor).Hom k (funToFunFib (ULift.down e).toFunctor)
      (funToFunFib (ULift.down e').toFunctor) :=
  ⟨fun x => ofTwistedHomUApp p x, fun _ =>
    @Subsingleton.elim _ (((liftDisc B).isDiscrete γ').subsingleton _ _) _ _⟩

variable (A B) in
/-- **The vertical functor from `Hom_U(Ā, B)` to `Ā → B`**: a functor goes to its section, and a
square to the natural transformation of its `eqToHom`s. -/
def ofTwistedHomU : VertFunctor (twistedHomUDisp A B) (funDisp A B.toFunctor) where
  obj e := funToFunFib (ULift.down e).toFunctor
  map p := ofTwistedHomUMap p
  map_id _ := funDisp_hom_ext _ _
  map_comp _ _ := funDisp_hom_ext _ _

/-- `ofTwistedHomU` is a left inverse of `toTwistedHomU`. -/
theorem toTwistedHomU_ofTwistedHomU :
    toTwistedHomU A B ⋙ᵥ ofTwistedHomU A B = VertFunctor.id (funDisp A B.toFunctor) :=
  DispFunctor.ext funToFunFib_funFibToFun fun {_ γ'} {k} {s t} _ =>
    funHom_hext k (funToFunFib_funFibToFun s) (funToFunFib_funFibToFun t) fun x =>
      @hom_heq_of_isDiscrete _ _ ((liftDisc B).isDiscrete γ') _ _ _ _
        (congrArg (fun s : FunFib A B _ =>
          ((CatModel.lift B.toFunctor).map k).toFunctor.obj (s.obj x))
          (funToFunFib_funFibToFun s))
        (congrArg (fun t : FunFib A B γ' => t.obj (((CatModel.lift A).map k).toFunctor.obj x))
          (funToFunFib_funFibToFun t)) _ _

/-- `ofTwistedHomU` is a right inverse of `toTwistedHomU`. -/
theorem ofTwistedHomU_toTwistedHomU :
    ofTwistedHomU A B ⋙ᵥ toTwistedHomU A B = VertFunctor.id (twistedHomUDisp A B) :=
  DispFunctor.ext (fun _ => rfl) fun _ => heq_of_eq (twistedHomAtDisp_hom_ext _ _)

variable (A B) in
/-- The sections of `Ā → B` and of `Hom_U(Ā, B)` correspond along the vertical isomorphism. -/
def twistedDunivSectionEquiv :
    (funDisp A B.toFunctor).Section ≃ (twistedHomUDisp A B).Section where
  toFun := (toTwistedHomU A B).mapSection
  invFun := (ofTwistedHomU A B).mapSection
  left_inv S := (VertFunctor.mapSection_comp _ _ S).trans
    ((congrArg (VertFunctor.mapSection · S) toTwistedHomU_ofTwistedHomU).trans
      (VertFunctor.mapSection_id S))
  right_inv S := (VertFunctor.mapSection_comp _ _ S).trans
    ((congrArg (VertFunctor.mapSection · S) ofTwistedHomU_toTwistedHomU).trans
      (VertFunctor.mapSection_id S))

variable (A B) in
/-- **Twisted directed univalence**: the terms of `Ā → B` are those of `Hom_U(Ā, B)`. -/
def twistedDunivEquiv : Tm(Γ, funTwist A B.toFunctor) ≃ Tm(Γ, twistedHomU A B) :=
  (Equiv.cast (congrArg (fun X => Tm(Γ, X)) (funTwist_eq A B.toFunctor))).trans
    (DisplayedModel.Tm.sectionEquiv.trans ((twistedDunivSectionEquiv A B).trans
      DisplayedModel.Tm.sectionEquiv.symm))

/-- The section of `Ā → B` of a term: that of its transport along `funTwist_eq`. -/
abbrev funTwistSection (t : Tm(Γ, funTwist A B.toFunctor)) : (funDisp A B.toFunctor).Section :=
  DisplayedModel.Tm.toSection
    (Equiv.cast (congrArg (fun X => Tm(Γ, X)) (funTwist_eq A B.toFunctor)) t)

/-- Twisted directed univalence sends a term to the term of the image of its section. The kernel
checks this without reducing the transport along `funTwist_eq`, on which the elaborator times
out. -/
theorem twistedDunivEquiv_eq (t : Tm(Γ, funTwist A B.toFunctor)) :
    twistedDunivEquiv A B t =
      DisplayedModel.Tm.ofSection ((toTwistedHomU A B).mapSection (funTwistSection t)) := by
  kernel_rfl'

end Iso

/-! ## Stability under substitution -/

section Pull

/-- `Equiv.cast` sends a term to a heterogeneously equal one. -/
theorem equivCast_heq {α β : Sort _} (h : α = β) (x : α) : Equiv.cast h x ≍ x := by
  cases h
  rfl

variable {Γ Δ : Cat.{v + 1, v + 1}}

/-- The objects of heterogeneously equal sections of equal displayed categories are
heterogeneously equal. -/
theorem section_obj_heq {D D' : Displayed.{v + 1, v + 1} Δ} (hD : D = D') {S : D.Section}
    {S' : D'.Section} (h : S ≍ S') (δ : Δ) : S.obj δ ≍ S'.obj δ := by
  subst hD
  cases h
  rfl

/-- Sections of equal displayed categories whose morphisms are unique are heterogeneously equal if
their objects are. -/
theorem section_hext_of_subsingleton {D D' : Displayed.{v + 1, v + 1} Δ} (hD : D = D')
    (hsub : ∀ {δ δ' : Δ} {f : δ ⟶ δ'} {x y} (φ ψ : D.Hom f x y), φ = ψ) {S : D.Section}
    {S' : D'.Section} (hobj : ∀ δ, S.obj δ ≍ S'.obj δ) : S ≍ S' := by
  subst hD
  have hobj' := fun δ => eq_of_heq (hobj δ)
  exact heq_of_eq (Section.ext hobj' fun {δ δ'} f =>
    (cast_heq (congrArg₂ (D.Hom f) (hobj' δ) (hobj' δ')) (S.map f)).symm.trans
      (heq_of_eq (hsub _ _)))

/-- Sections of equal displayed categories whose terms are heterogeneously equal are
heterogeneously equal. -/
theorem section_heq_of_ofSection_heq {D D' : Displayed.{v + 1, v + 1} Δ} (hD : D = D')
    {S : D.Section} {S' : D'.Section}
    (h : DisplayedModel.Tm.ofSection S ≍ DisplayedModel.Tm.ofSection S') : S ≍ S' := by
  subst hD
  exact heq_of_eq (DisplayedModel.Tm.sectionEquiv.symm.injective (eq_of_heq h))

/- `A` and `B` are declared after `σ`, as in `Shared/FunTwist`. -/
variable (σ : Δ ⟶ Γ) (A : Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ)

/-- The reindexing of the displayed category of `Hom_U(Ā, B)` along `σ` is that of `σ ⋙ A` and
`σ ⋙ B`, by `rfl` in the kernel. -/
theorem twistedHomUDisp_pull :
    DisplayedCat.pull σ (twistedHomUDisp A B) =
      twistedHomUDisp (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B) := by
  kernel_rfl'

/-- **`Hom_U(Ā, B)` is stable under substitution**, through its displayed category. The two
straightened types are equal by `rfl` too, but the kernel takes some 20 seconds to check it. -/
theorem twistedHomU_pull :
    (twistedHomU A B)⦃σ⦄ = twistedHomU (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B) := by
  kernel_exact (DisplayedModel.straightenObj_pull σ (twistedHomUDisp A B)).trans
    (congrArg Straightening.straightenObj (twistedHomUDisp_pull σ A B))

/-- The functor of a section of the constant family is the same for `A` and `B` at `σ δ` and for
`σ ⋙ A` and `σ ⋙ B` at `δ`. -/
theorem funFibToFun_pull {δ : Δ} (s : FunFib (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B) δ)
    (s' : FunFib A B (σ.toFunctor.obj δ)) (h : s ≍ s') : funFibToFun s = funFibToFun s' := by
  obtain rfl : s = cast (funPiFib_pull σ A B.toFunctor δ).symm s' :=
    eq_of_heq (h.trans (cast_heq _ _).symm)
  kernel_rfl'

variable {A B}

/-- **The vertical functor `toTwistedHomU` commutes with reindexing**: the image of a section
`T'` over the reindexing of `T` along `σ` is the reindexing of the image of `T`. -/
theorem toTwistedHomU_mapSection_pull (T : (funDisp A B.toFunctor).Section)
    (T' : (funDisp (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B).toFunctor).Section)
    (h : T' ≍ T.pull σ) :
    (toTwistedHomU (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B)).mapSection T' ≍
      ((toTwistedHomU A B).mapSection T).pull σ :=
  section_hext_of_subsingleton (twistedHomUDisp_pull σ A B).symm twistedHomAtDisp_hom_ext
    fun δ => heq_of_eq (congrArg (fun H => ULift.up.{v + 1} (Functor.toCatHom H))
      (funFibToFun_pull σ A B _ _ (section_obj_heq (funDisp_pull σ A B.toFunctor).symm h δ)))

/-- **The section of a substituted term of `Ā → B` is the reindexing of its section**: both terms
are the terms of their sections, and the term of a section, substituted, is the term of the
reindexed section. -/
theorem funTwistSection_pull (t : Tm(Γ, funTwist A B.toFunctor))
    (t' : Tm(Δ, funTwist (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B).toFunctor)) (h : t' ≍ t⦃σ⦄) :
    funTwistSection t' ≍ (funTwistSection t).pull σ := by
  have h₀ : DisplayedModel.Tm.ofSection (funTwistSection t) ≍ t :=
    (heq_of_eq (DisplayedModel.Tm.sectionEquiv.left_inv _)).trans (equivCast_heq _ t)
  have h₀' : DisplayedModel.Tm.ofSection (funTwistSection t') ≍ t' :=
    (heq_of_eq (DisplayedModel.Tm.sectionEquiv.left_inv _)).trans (equivCast_heq _ t')
  have h₁ : t⦃σ⦄ ≍ DisplayedModel.Tm.ofSection ((funTwistSection t).pull σ) :=
    (Tm.pull_hcongr σ (funTwist_eq A B.toFunctor) h₀.symm).trans
      (DisplayedModel.Tm.ofSection_pull σ _)
  exact section_heq_of_ofSection_heq (funDisp_pull σ A B.toFunctor).symm
    (h₀'.trans (h.trans h₁))

/-- **Twisted directed univalence is natural in `Γ`**, up to the equalities `funTwist_pull` and
`twistedHomU_pull`: the image of the substituted term is the substitution of the image. -/
theorem twistedDunivEquiv_pull (t : Tm(Γ, funTwist A B.toFunctor)) :
    (twistedDunivEquiv A B t)⦃σ⦄.castTy (twistedHomU_pull σ A B) =
      twistedDunivEquiv (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B)
        (t⦃σ⦄.castTy (funTwist_pull σ A B.toFunctor)) := by
  rw [twistedDunivEquiv_eq, twistedDunivEquiv_eq]
  exact eq_of_heq ((Tm.castTy_heq _ _).trans ((DisplayedModel.Tm.ofSection_pull σ _).trans
    (DisplayedModel.Tm.ofSection_hext (twistedHomUDisp_pull σ A B)
      (toTwistedHomU_mapSection_pull σ _ _
        (funTwistSection_pull σ t _ (Tm.castTy_heq _ _))).symm)))

end Pull

end ComprehensionCategory.OverCat
