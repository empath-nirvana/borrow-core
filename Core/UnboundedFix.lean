import Core.BoundedFix

/-!
# Core — the unbounded fixed point  `[spec §20]`

`unbounded_fix : !U(!U((1 ⊕ !U(A ⊸ C)) ⊗ A ⊸ C) ⊗ A ⊸ C)`, the primitive `unboundedFix 0`, at every
computation type `C`: `bounded_fix` with no budget. The primitive counts how deep its calls are,
and the host has a limit (`Host.fixLimit`): the self-reference is `inj₂ (λx. unbounded_fix (s, x))`
below the limit, and `inj₁ ()` at it, as `bounded_fix`'s is at a spent budget. So the constant is
total at every host, by induction on the distance to the limit (`ufixSelf_valid`), and the relation
is unchanged.

A program that runs has no limit. `Core/Unbounded.lean` takes every theorem here, which is at every
limit, to the machine with none.
-/

noncomputable section

variable {ℍ : BoCa.Host} [BoCa.HostIs ℍ]

namespace BoCa.Fig16.LogRel.Core
open BoCa
open BoCa.Fig16
open BoCa.Fig16.BoLo
open BoCa.BoLo (Head Kont)
open BoCa.Lifetime (LSub LifeCtx LifeVar)

/-- `unbounded_fix : !U(!U((1 ⊕ !U(A ⊸ C)) ⊗ A ⊸ C) ⊗ A ⊸ C)`.  `[spec §20]` -/
abbrev unboundedFixTy (A : VTy) (C : CTy) : VTy :=
  .bang (.thunk (.arr (.tensor (fixStepTy A C) A) C))

/-- The redex `unbounded_fix (s, a)`, `d` calls deep. -/
abbrev unboundedFixE (d : Nat) (s a : Val) : Expr :=
  .app (.val (.prim (.unboundedFix d))) (.val (Val.pair s a))

/-- The `unboundedFix` step.  `[spec §20]` -/
theorem cC_unboundedFix (C : CTy) (d : Nat) (s a : Val) (ls : List SRec) (δ : LSub) :
    Entails (cC C ls δ (unboundedFixNext ℍ.fixLimit s d a)) (cC C ls δ (unboundedFixE d s a)) :=
  cC_head C (fun μ => Head.unboundedFix μ s d a) rfl ls δ

/-- **The self-reference.** With the step valid at `ls₀`, the self-reference is valid at every
depth, at every list `Ext`-above `ls₀`; by induction on the distance to the limit.  `[spec §20]` -/
theorem ufixSelf_valid {A : VTy} {C : CTy} {δ : LSub} {ls₀ : List SRec} (s : Val)
    (hs : vP (fixStepTy A C) ls₀ δ s PMap.empty) :
    ∀ (n d : Nat) (ls : List SRec), ℍ.fixLimit - d = n → Ext ls₀ ls PMap.empty →
      vP (fixSelfTy A C) ls δ (ufixSelf ℍ.fixLimit s d) PMap.empty := by
  intro n
  induction n with
  | zero =>
      intro d ls hd _
      unfold ufixSelf
      rw [if_pos (by omega)]
      exact Or.inl ⟨Val.unit, pure_sep_mk rfl ⟨rfl, rfl⟩⟩
  | succ j ih =>
      intro d ls hd hext
      unfold ufixSelf
      rw [if_neg (by omega)]
      refine Or.inr ⟨_, pure_sep_mk rfl ⟨rfl, fun ls' hext' x ρ₁ ρ₂ hx hc => ?_⟩⟩
      obtain rfl := eq_of_compS_empty_left hc
      refine cC_head C (fun μ => Head.beta μ _ x) rfl ls' δ _ ?_
      rw [ufixSelf_body_subst]
      refine cC_unboundedFix C (d + 1) s x ls' δ _ ?_
      exact hs.2 ls' (hext.trans hext') (Val.pair (ufixSelf ℍ.fixLimit s (d + 1)) x) _ _
        ⟨ufixSelf ℍ.fixLimit s (d + 1), x, pure_sep_mk rfl
          ⟨PMap.empty, _, compS_empty_left _, ih (d + 1) ls' (by omega) (hext.trans hext'), hx⟩⟩
        (compS_empty_left _)

/-- **`unbounded_fix` is sound**, at every host, so at every limit.  `[spec §20]` -/
theorem unboundedFix_compatX {Δ : LifeCtx} {Γ : Ctx VTy} {A : VTy} {C : CTy} (hΓ : Ctx.DeadP Γ) :
    SemV Δ Γ (.val (.prim (.unboundedFix 0))) (unboundedFixTy A C) := by
  refine sem_const hΓ rfl fun δ ls _ => ⟨rfl, ?_⟩
  intro ls' _ v σ τ hv hcomp
  obtain rfl := eq_of_compS_empty_left hcomp
  show cC C ls' δ (.app (.val (Val.prim (.unboundedFix 0))) (.val v)) _
  obtain ⟨s, a, hk⟩ := hv
  obtain ⟨rfl, σ₁, σ₂, hc, hs, ha⟩ := pure_sep_iff.mp hk
  have e₁ : σ₁ = PMap.empty := hs.1
  subst e₁
  rw [eq_of_compS_empty_left hc]
  refine cC_unboundedFix C 0 s a ls' δ _ ?_
  exact hs.2 ls' (Ext.refl _ _) (Val.pair (ufixSelf ℍ.fixLimit s 0) a) σ₂ σ₂
    ⟨ufixSelf ℍ.fixLimit s 0, a, pure_sep_mk rfl
      ⟨PMap.empty, σ₂, compS_empty_left σ₂,
        ufixSelf_valid s hs _ 0 ls' rfl (Ext.refl _ _), ha⟩⟩ (compS_empty_left σ₂)

end BoCa.Fig16.LogRel.Core
