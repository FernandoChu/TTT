import ComprehensionCategory.Model.OverCat.Shared.HomElim
import ComprehensionCategory.Model.OverCat.Shared.HomDisc
import ComprehensionCategory.Model.OverCat.Shared.Pi
import ComprehensionCategory.Model.OverCat.Shared.Universe
import ComprehensionCategory.Model.OverCat.Shared.TwistDisc

/-!
# The Yoneda lemma

The paper's lemma before the Yoneda corollary (`lem:yoneda`): for a type `A` in the empty context,
a context `Γ` and terms `F : A → U_s` and `a₀ : A` in context `Γ`, the terms of `F b` in the context
of Hom-elimination are those of `F a₀`:

```
  Tm(Γ ▹ b : A ▹ f : Homₐ(ā₀, b), F b) ≅ Tm(Γ, F a₀)          (yonedaEquiv)
```

`A` is a category of level `v + 1`, seen in context `Γ` as the constant type at `A`, of the
category model (`CatModel.constTy Γ A`) and of the contravariant one. `A → U_s` is the Π-type of
the universe of discrete types of level `v` over it (`copresheafTy`, `Shared/Pi`,
`Shared/Universe`), `F b` the application of `F` decoded, a discrete type in context `Γ ▹ b : A`
(`app F`), and `F a₀` its substitution `(app F)⦃a₀.sec⦄` (`appAt F a₀`).

The proof is that of the paper, with `r = homElimR a₀` the substitution `[a₀/b, refl_a₀/f]`:

* `yonedaFun θ := θ[a₀/b, refl_a₀/f]`, the substitution along `r`, a term of `F a₀`.
* `yonedaInv k := j(f, k)`, Hom-Elim with the motive `F b` and the premise `k`. It corresponds to
  the transport of HoTT.
* `yonedaFun (yonedaInv k) = k` (`yonedaFun_yonedaInv`) is Hom-Comp, `j(refl_a₀, k) ≡ k`.
* `yonedaInv (yonedaFun θ) = θ` (`yonedaInv_yonedaFun`): with `θ* := yonedaFun θ`, Hom-Elim with
  the motive `Hom_{F b}(θ, j(f, θ*))`, from `θ` to its round trip (`roundTripHom`), and the
  premise `Refl_{θ*}` (`yonedaRefl`) gives a term of the motive (`roundTripHomTm`), and Hom-Disc
  concludes, since `F b` is discrete.
  The premise is a term of the motive along `r`, which is `Hom_{F a₀}(θ*, θ*)`
  (`roundTripHom_pull_homElimR`): the Hom-type is stable under substitution, and `j(f, θ*)` is `θ*`
  along `r`, by Hom-Comp. As in the paper, it is Hom-Intro at `θ*`, a term of the twisted
  Hom-type `Hom_{F a₀}(θ̄*, θ*)`, which is `Hom_{F a₀}(θ*, θ*)` by Twist-Disc. This holds for any
  term of a discrete type (`reflAtDisc`), and is proved so.

The Hom-type of `F b` is that of the discrete model (`Shared/HomDisc`), so the terms `θ` and
`j(f, θ*)` of the category model are seen there by `discTm`, the inverse of
`forgetComprehensionMap.tmEquiv`, which keeps the sections. Hom-Elim takes the motive back in the
category model, through the inclusion.

Twist-Disc holds by the op-Disc rules of `Shared/OpDisc`, from the axiom `emptyUnique`, which this
file sees through `Shared/TwistDisc`. So the lemma depends on the axiom, and not only on the
hypothesis `hE`, which Hom-Disc and the motive still take.

The file declares three rules, as conveniences (section Helpers), each oriented from left to right:

* `pull_homElimCod_homElimR`: `P⦃homElimCod a₀⦄⦃homElimR a₀⦄ ↦ P⦃a₀.sec⦄`. So the type
  `(F b)[a₀/b, refl_a₀/f]` is `F a₀`, and `yonedaFun` and `yonedaInv` need no transport along an
  equality of types;
* `homComp`, Hom-Comp: `(homElim D d)⦃homElimR a₀⦄ ↦ d`, so `yonedaFun_yonedaInv` holds by `rfl`;
* `discTm_pull`: `(discTm t)⦃σ⦄ ↦ discTm (t⦃σ⦄)`, so that Hom-Comp applies under `discTm`: `θ` and
  `j(f, θ*)`, seen in the discrete model, are both `θ*` along `r`, definitionally.

The equalities of types are checked in the kernel (`kernel_exact`, `kernel_rfl'`), since the
elaborator times out on most of them. The kernel checks them quickly for a discrete type `B` that
is a variable, but takes seconds per step at `F a₀`, a substitution of the decoded application of
`F`: hence `reflAtDisc` is proved for any `B`, and only instantiated at `F a₀`.
-/

universe u v

namespace ComprehensionCategory.OverCat

open CategoryTheory Displayed Displayed.Opfibration.Straightening Displayed.Discrete
  Displayed.Discrete.Straightening CatModel DiscreteModel

open scoped Displayed

/-! ## Helpers: rules for this file

These are not part of the lemma, but conveniences that make three equations definitional in this
file, so that the proof below reads as in the paper. The rules are declared here only, and are seen
by this file and the `Readme`s that import it. -/

/-- **`P[a₀/b, refl_a₀/f]` is `P a₀`, as a rule**: for a type `P` in context `Γ ▹ b : B`, its
weakening to the context of Hom-elimination, substituted along `r`, is `P⦃a₀.sec⦄`, since `r`
followed by the codomain is the section of `a₀` (`homElimR_homElimCod`). This is not `rfl`: the
values of `r` are those of the section of `a₀`, whose first components are the points of `Γ`, while
those of the values of `a₀.sec` only equal them. The rule is declared after
`PreSplitFib.pull_comp`, with the same head, and is used first on the terms that it matches. -/
@[rewrite_rule]
theorem pull_homElimCod_homElimR {Γ : Cat.{u, u}} {B : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, B))
    (P : ICatLax.{u, u}.Ty (Γ ▹ B)) : P⦃homElimCod a₀⦄⦃homElimR a₀⦄ = P⦃a₀.sec⦄ := by
  kernel_exact congrArg (fun τ => P⦃τ⦄) (homElimR_homElimCod a₀)

-- Hom-Comp, `j(refl_a₀, d) ≡ d`, as a rule: `(homElim D d)⦃homElimR a₀⦄` rewrites to `d`.
attribute [rewrite_rule] homComp

/-- A term of a discrete type, in the category model, as a term of the discrete model, with the
same section: the inverse of `forgetComprehensionMap.tmEquiv`, as a constant for the rule
`discTm_pull`. -/
def discTm {Γ : Cat.{u, u}} {P : IDisc.{u, u}.Ty Γ}
    (t : Tm(Γ, forgetComprehensionMap.toPre.obj P)) : Tm(Γ, P) :=
  forgetComprehensionMap.tmEquiv.symm t

/-- **Seeing a term in the discrete model commutes with substitution, as a rule**, from the fact
for any strict map (`StrictComprehensionMap.tmEquiv_pull`). With Hom-Comp, the terms `θ` and
`j(f, θ*)` are then equal along `r` in the discrete model too, definitionally. -/
@[rewrite_rule]
theorem discTm_pull {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {P : IDisc.{u, u}.Ty Γ}
    (t : Tm(Γ, forgetComprehensionMap.toPre.obj P)) :
    (discTm t)⦃σ⦄ = discTm (P := P⦃σ⦄) (t⦃σ⦄) :=
  forgetComprehensionMap.tmEquiv.injective
    (by kernel_exact eq_of_heq (forgetComprehensionMap.tmEquiv_pull σ (discTm t)))

/-- Terms with the same image in the discrete model are equal. -/
theorem discTm_injective {Γ : Cat.{u, u}} {P : IDisc.{u, u}.Ty Γ} :
    Function.Injective (discTm (P := P)) :=
  forgetComprehensionMap.tmEquiv.symm.injective

/-! ## `Refl_t` for a term of a discrete type, by Hom-Intro and Twist-Disc

For a term `t` of a discrete type `B`, Hom-Intro at `t` is a term of the twisted Hom-type
`Hom_B(t̄, t)`, which Twist-Disc makes the Hom-type `Hom_B(t, t)` (`reflAtDisc`). `B` is seen in
the category model through the inclusion, as `forgetComprehensionMap.toPre.obj B`, which the
op-Disc rules make its own opposite: `t` is a term of `Bᵒᵖ`, and the context
`Γ ▹ B ▹ (B⦃𝐩 B⦄)ᵒᵖ` of the Hom-type is the context `Γ ▹ B ▹ B⦃𝐩 B⦄` of its twist. The type of
`refl_t` is then the Hom-type of `t` and `t`, seen in the displayed model (`reflAt_ty_disc`),
through:

* Twist-Disc (`twist_homFunctor_disc`), substituted along `[t/a][t/b]`;
* the inclusion of the category model into the displayed model, which commutes with substitution
  (`catToDispComprehensionMap.obj_pull`);
* the substitution `[t/a][t/b]`, which is the pairing of `t` with itself
  (`sec_comp_sec_weak_disc`), along which the Hom-type of two terms is substituted (`homAt`).

`refl_t` is brought back to the category model by Lift-Elim (`tmEquivCatToDisp`), and to the
discrete model, where its type is the Hom-type of the discrete model (`homDiscAt_eq`). -/

section ReflDisc

variable {Γ : Cat.{u, u}} {B : IDisc.{u, u}.Ty Γ}

variable (B) in
/-- **Twist-Disc for the Hom-type of a discrete type**: the twisted Hom-type of `B` is its Hom-type,
seen in the displayed model. -/
theorem twist_homFunctor_disc :
    twist (homFunctor (forgetComprehensionMap.toPre.obj B)) =
      catToDisp (homFunctor (forgetComprehensionMap.toPre.obj B)) := by
  kernel_exact twist_disc (B⦃𝐩 B⦄) (homFunctor (forgetComprehensionMap.toPre.obj B))

/-- **The substitution `[t/a][t/b]` of Hom-Intro is the pairing of `t` with itself**, along which
the Hom-type of two terms is substituted (`homAt`), checked componentwise. The opposite of `B` is
`B` by the op-Disc rules, so that the two sides have the same codomain. -/
theorem sec_comp_sec_weak_disc (t : Tm(Γ, forgetComprehensionMap.toPre.obj B)) :
    t.sec ≫ (t⦃𝐩 (forgetComprehensionMap.toPre.obj B)⦄).sec =
      consSec t.sec (t.castTy (pull_sec_op_weak t).symm) :=
  Cat.Hom.ext (Functor.hext (fun _ => by kernel_rfl') fun _ _ _ => by kernel_rfl')

/-- **Hom-Intro at a term `t` of a discrete type is a term of `Hom_B(t, t)`**: the twisted Hom-type,
substituted along `[t/a][t/b]`, is by Twist-Disc the Hom-type, substituted along the pairing of `t`
with itself, seen in the displayed model. -/
theorem reflAt_ty_disc (t : Tm(Γ, forgetComprehensionMap.toPre.obj B)) :
    ((twist (homFunctor (forgetComprehensionMap.toPre.obj B)))⦃
        (t⦃𝐩 (forgetComprehensionMap.toPre.obj B)⦄).sec⦄)⦃t.sec⦄ =
      catToDisp (forgetComprehensionMap.toPre.obj
        (homAt (A := forgetComprehensionMap.toPre.obj B) t t)) := by
  calc _ = catToDisp ((homFunctor (forgetComprehensionMap.toPre.obj B))⦃
          (t⦃𝐩 (forgetComprehensionMap.toPre.obj B)⦄).sec⦄⦃t.sec⦄) := by
        -- Twist-Disc, and the inclusion into the displayed model commutes with substitution.
        kernel_exact (congrArg (·⦃(t⦃𝐩 (forgetComprehensionMap.toPre.obj B)⦄).sec⦄⦃t.sec⦄)
          (twist_homFunctor_disc B)).trans
          ((catToDispComprehensionMap.obj_pull t.sec _).trans (congrArg (·⦃t.sec⦄)
            (catToDispComprehensionMap.obj_pull _
              (homFunctor (forgetComprehensionMap.toPre.obj B))))).symm
    _ = _ := by
        -- The substitutions compose to the pairing of `t` with itself.
        kernel_exact congrArg
          (fun σ => catToDisp ((homFunctor (forgetComprehensionMap.toPre.obj B))⦃σ⦄))
          (sec_comp_sec_weak_disc t)

/-- **`Refl_t`, for a term `t` of a discrete type**: Hom-Intro at `t`, a term of the Hom-type
`Hom_B(t, t)` by Twist-Disc (`reflAt_ty_disc`), brought back to the category model (Lift-Elim),
in the Hom-type of the discrete model. It has the type of `homDiscRefl hE t`, which is built from
the values of `t`, with no Twist-Disc. -/
def reflAtDisc (hE : EmptyUnique.{u}) (t : Tm(Γ, B)) : Tm(Γ, homDiscAt (Tm.toOp hE t) t) :=
  (discTm ((tmEquivCatToDisp _).symm ((reflAt (forgetComprehensionMap.tmEquiv t)).castTy
    (reflAt_ty_disc _)))).castTy (by kernel_exact (homDiscAt_eq (Tm.toOp hE t) t).symm)

end ReflDisc

/-! ## The types `A → U_s`, `F b` and `F a₀`

A category `A`, a type in the empty context, is in context `Γ` the constant type at `A`, covariant
and contravariant, and the two extensions of `Γ` by it are the same category, by `rfl`.
So the application of a term `F` of `A → U_s`, a term of the universe in the contravariant
extension, decodes to a discrete type `F b` in context `Γ ▹ b : A` (`app F`). -/

variable {Γ : Cat.{v + 1, v + 1}} {A : Cat.{v + 1, v + 1}}

variable (Γ A) in
/-- The type `A → U_s` in context `Γ`, for a category `A`, a type in the empty context: the Π-type
of the universe of discrete types over the constant type at `A`, contravariant. -/
abbrev copresheafTy : ICatLax.{v + 1, v + 1}.Ty Γ :=
  piTy (CatOpModel.constTy Γ A) (UDisc _)

/-- `F b`, in the category model. -/
abbrev app (F : Tm(Γ, copresheafTy Γ A)) :
    ICatLax.{v + 1, v + 1}.Ty (Γ ▹ CatModel.constTy Γ A) :=
  forgetComprehensionMap.toPre.obj <| liftDisc (ElDisc (piApp F))

/-- `F a₀`: the type `F b`, substituted by `a₀`. -/
abbrev appAt (F : Tm(Γ, copresheafTy Γ A)) (a₀ : Tm(Γ, CatModel.constTy Γ A)) :
    ICatLax.{v + 1, v + 1}.Ty Γ :=
  (app F)⦃a₀.sec⦄

variable {F : Tm(Γ, copresheafTy Γ A)} {a₀ : Tm(Γ, CatModel.constTy Γ A)}

/-! ## The bijection -/

/-- `θ[a₀/b, refl_a₀/f]`: the substitution of a term of `F b` along `r`, a term of `F a₀`. -/
def yonedaFun (θ : Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄)) : Tm(Γ, appAt F a₀) :=
  θ⦃homElimR a₀⦄

/-- `j(f, k)`: Hom-Elim with the motive `F b` and the premise `k`, a term of `F a₀`. It corresponds
to the transport of HoTT. -/
def yonedaInv (k : Tm(Γ, appAt F a₀)) : Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄) :=
  homElim ((app F)⦃homElimCod a₀⦄) k

/-- **`j(refl_a₀, k) ≡ k`**: this is Hom-Comp, a rule in this file. -/
theorem yonedaFun_yonedaInv (k : Tm(Γ, appAt F a₀)) : yonedaFun (yonedaInv k) = k :=
  rfl

/-! ## `j(f, θ*) ≡ θ`, by Hom-Elim and Hom-Disc

For a term `θ` of `F b`, with `θ* := θ[a₀/b, refl_a₀/f]`. The Hom-type of `F b` is that of the
discrete model, so `θ`, `j(f, θ*)` and `θ*` are taken there (`toDisc`, `yonedaFunDisc`). -/

variable (hE : EmptyUnique.{v + 1}) (θ : Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄))

-- The proof does not unfold `F b`, and the elaborator times out reducing its substitutions.
attribute [local irreducible] liftDisc

/-- A term of `F b`, as a term of the discrete model, with the same section. -/
abbrev toDisc (t : Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄)) :
    Tm(homElimCtx a₀, (liftDisc (ElDisc (piApp F)))⦃homElimCod a₀⦄) :=
  discTm t

/-- `θ*`, the term `θ[a₀/b, refl_a₀/f]` of `F a₀`, in the discrete model: the term `θ` of `F b`
substituted along `r`, which is `discTm (yonedaFun θ)` by the rule `discTm_pull`. -/
abbrev yonedaFunDisc : Tm(Γ, (liftDisc (ElDisc (piApp F)))⦃homElimCod a₀⦄⦃homElimR a₀⦄) :=
  (toDisc θ)⦃homElimR a₀⦄

/-- **The motive `Hom_{F b}(θ, j(f, θ*))`**, a type of the discrete model: the Hom-type from `θ` to
its round trip `j(f, θ*) = yonedaInv (yonedaFun θ)`. The term `θ`, in the contravariant position,
is a term of `(F b)ᵒᵖ`, which is `F b` if empty types are unique. -/
abbrev roundTripHom : IDisc.{v + 1, v + 1}.Ty (homElimCtx a₀) :=
  homDiscAt (Tm.toOp hE (toDisc θ)) (toDisc (yonedaInv (yonedaFun θ)))

/-- **The motive along `r` is `Hom_{F a₀}(θ*, θ*)`**: the Hom-type is stable under substitution, and
`j(f, θ*)[a₀/b, refl_a₀/f]` is `θ*` by Hom-Comp. -/
theorem roundTripHom_pull_homElimR :
    (roundTripHom hE θ)⦃homElimR a₀⦄ =
      homDiscAt (Tm.toOp hE (yonedaFunDisc θ)) (yonedaFunDisc θ) := by
  kernel_exact (pull_homDiscAt (homElimR a₀) (Tm.toOp hE (toDisc θ))
    (toDisc (yonedaInv (yonedaFun θ)))).trans
    (congrArg (homDiscAt · (yonedaFunDisc θ)) (toOp_pull hE (homElimR a₀) (toDisc θ)))

/-- **The premise `Refl_{θ*}`**, a term of `Hom_{F a₀}(θ*, θ*)`, the motive along `r`: Hom-Intro at
`θ*`, a term of the twisted Hom-type, which is the Hom-type by Twist-Disc (`reflAtDisc`), seen in
the category model. -/
def yonedaRefl : Tm(Γ, (forgetComprehensionMap.toPre.obj (roundTripHom hE θ))⦃homElimR a₀⦄) :=
  (forgetComprehensionMap.tmEquiv (reflAtDisc hE (yonedaFunDisc θ))).castTy (by
    kernel_exact congrArg forgetComprehensionMap.toPre.obj (roundTripHom_pull_homElimR hE θ).symm)

/-- **Hom-Elim: the term `j(f, Refl_{θ*})` of `Hom_{F b}(θ, j(f, θ*))`**, with the motive
`roundTripHom` and the premise `yonedaRefl`. The motive is elaborated without its expected type,
which the elaborator is slow to unify with its type, unfolding `homElimCtx a₀`. -/
def roundTripHomTm : Tm(homElimCtx a₀, roundTripHom hE θ) :=
  discTm (homElim (forgetComprehensionMap.toPre.obj (roundTripHom hE θ) :) (yonedaRefl hE θ))

include hE in
/-- **`j(f, θ*) ≡ θ`, by discreteness of `F b`**: there is a term of `Hom_{F b}(θ, j(f, θ*))`
(`roundTripHomTm`), so the two terms are equal (Hom-Disc). -/
theorem yonedaInv_yonedaFun : yonedaInv (yonedaFun θ) = θ :=
  (discTm_injective
    (eq_of_homDiscAt hE (toDisc θ) (toDisc (yonedaInv (yonedaFun θ))) (roundTripHomTm hE θ))).symm

variable (F a₀) in
/-- **The paper's lemma before the Yoneda corollary**: for a type `A` in the empty context and
terms `F : A → U_s` and `a₀ : A` in context `Γ`, the terms of `F b` in context
`Γ ▹ b : A ▹ f : Homₐ(ā₀, b)` are those of `F a₀` in context `Γ`, by substitution along the
reflexivity and Hom-Elim. -/
def yonedaEquiv : Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄) ≃ Tm(Γ, appAt F a₀) where
  toFun := yonedaFun
  invFun := yonedaInv
  left_inv := yonedaInv_yonedaFun hE
  right_inv := yonedaFun_yonedaInv

end ComprehensionCategory.OverCat
