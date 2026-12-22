import Core.Demonic

/-!
# Core — the Fundamental Property and adequacy of `CDerivesP` under `PinLaw`  `[spec §29]`

* `fundamentalC_pin`: every `CDerivesP` derivation is sound, given `PinLaw`: `fundamentalX`
  (`Core/Fundamental.lean`) at `{pin := true}`. R1's case is `PinLaw.lendFrame` at the form `ref`,
  at the induction hypothesis of its callback; `nilDead`'s is `semC_dead`. A lend nested in a callback
  is a case of the callback's derivation.
* `PinLaw.stop`: R1's compatibility lemma at the rule's premises (`PinStop`), from the schema and
  `fundamentalC_pin`. `PinLaw.of_stop` is the converse, and `pinLaw_iff` the two together.
* `adequacyC_pin`, `adequacyD_pin`, `adequacyD_pin_safe`: a closed `F 1` program of `CDerivesP`
  runs to `()` at the empty memory, on one run and on every run, and no run is stuck.
* `CDerivesP.ofC`: every `CDerives` derivation is a `CDerivesP` one (`CDerivesX.mono`). A program
  that uses no relaxed rule is a `CDerives` program, and `Core.fundamentalC` / `Core.adequacyD`
  cover it with no hypothesis.
-/

noncomputable section

variable {ℍ : BoCa.Host} [BoCa.HostIs ℍ]

namespace BoCa.Fig16.LogRel.Core
open BoCa
open BoCa.Fig16
open BoCa.Fig16.BoLo
open BoCa.BoLo (Heap Steps Step1 Head Kont)
open BoCa.Lifetime (LSub LifeCtx LifeVar)

/-- Every `CDerives` derivation is a `CDerivesP` derivation: `CDerivesX.mono` at `{} ≤ {pin := true}`. -/
theorem CDerivesP.ofC {Δ : LifeCtx} {Γ : Ctx VTy} {e : Expr} {j : Jdg}
    (h : CDerives Δ Γ e j) : CDerivesP Δ Γ e j :=
  CDerivesX.mono (I := {}) (I' := {pin := true}) (JIdx.le_pin _) h

/-- **The Fundamental Property under `PinLaw`**: `fundamentalX` at `{pin := true}`. -/
theorem fundamentalC_pin (hPin : PinLaw (ℍ := ℍ)) {Δ : LifeCtx} {Γ : Ctx VTy} {e : Expr}
    {j : Jdg} (h : CDerivesP Δ Γ e j) : SemJ (ℍ := ℍ) Δ Γ e j :=
  fundamentalX (fun _ => hPin) h

/-- **R1's compatibility lemma, from `LendFrame` at `ref`.** The callback's relation is the
Fundamental Property at its derivation. -/
theorem PinLaw.stop (hPin : PinLaw (ℍ := ℍ)) : PinStop (ℍ := ℍ) :=
  fun _ _ _ _ _ _ _ _ hb hx hbx hΔx hT hB hBn hside hS hM1 hcb hdc hd hM =>
    hPin.lendFrame _ _ _ _ _ _ _ _ _ _ (.ref hT hside) hb hx hbx hΔx hB hBn hS hM1 hcb hdc hd hM
      (fundamentalC_pin hPin hM)

/-- **The schema from the compatibility lemma**: at `ref`, `LendFrame` is `PinStop` with the
callback's relation unused. -/
theorem PinLaw.of_stop (hS : PinStop (ℍ := ℍ)) : PinLaw (ℍ := ℍ) where
  lendFrame := by
    intro Δ x b P V B Δb d M S hf hb hx hbx hΔx hB hBn hS' hM1 hcb hdc hd hM _
    cases hf with
    | ref hT hside =>
      exact hS Δ x b _ B d M S hb hx hbx hΔx hT hB hBn hside hS' hM1 hcb hdc hd hM

/-- **`PinLaw` says what `PinStop` says.** -/
theorem pinLaw_iff : PinLaw (ℍ := ℍ) ↔ PinStop (ℍ := ℍ) := ⟨fun h => h.stop, PinLaw.of_stop⟩

/-- **Adequacy under `PinLaw`**: a closed `CDerivesP` computation of `F 1` runs from the empty
memory to `()` and the empty memory. -/
theorem adequacyC_pin (hPin : PinLaw (ℍ := ℍ)) {e : Expr}
    (h : CDerivesP LifeCtx.empty [] e (.comp (.ret .unit))) :
    BoCa.BoLo.Steps Adequacy.emptyMem e Adequacy.emptyMem (.val .unit) :=
  corollary33 e (fundamentalC_pin hPin h)

/-- **Adequacy on every run, under `PinLaw`**: every run of a closed `CDerivesP` computation of
`F 1` from the empty memory continues to `()` at the empty memory. -/
theorem adequacyD_pin (hPin : PinLaw (ℍ := ℍ)) {e : Expr}
    (h : CDerivesP LifeCtx.empty [] e (.comp (.ret .unit)))
    {μ₁ : Heap} {e₁ : Expr} (hs : Steps Adequacy.emptyMem e μ₁ e₁) :
    Steps μ₁ e₁ Adequacy.emptyMem (.val .unit) := by
  have hwp := fundamentalC_pin hPin h LSub.empty [] [] PMap.empty Adequacy.models_empty
    (gDenC_nil _ _)
  have hwp' : wpTS [] e (fun _ v => Fig16.BoLo.pure (v = Val.unit)) (PMap.empty : WRes) := by
    have he : substAll [] e = e := Adequacy.psub_nil 0 e
    rw [he] at hwp
    exact hwp
  obtain ⟨v, hsteps, rfl⟩ := theorem32D e (· = Val.unit) hwp' hs
  exact hsteps

/-- **Totality of an open computation, under `PinLaw`**: `total_open` at a `CDerivesP`
derivation. A computation of `F B` (the empty row) in a context `Γ`, closed by values `γ` in the
relation at a tagged typed world whose completion lowers to `μ`, reaches a value under every
allocator from every count.  `[spec §14, §50]` -/
theorem total_open_pin (hPin : PinLaw (ℍ := ℍ)) {Δ : LifeCtx} {Γ : Ctx VTy} {e : Expr} {B : VTy}
    (h : CDerivesP Δ Γ e (.comp (.ret B)))
    {δ : LSub} {γ : List Val} {ls : List SRec} {ρ ρf fρ : WRes} {ps : List FrameRec} {μ : Heap}
    (hδ : Δ.Models δ) (hγ : gDenC ls δ Γ γ ρ)
    (h1 : ResU.Hash ρf ρ) (h2 : ResU.CompS ρf ρ fρ) (h3 : TW fρ ps (rsOf ls))
    (h4 : Tagged fρ ps ls) (hμ : ResU.Lower fρ μ) (Al : BoCa.BoLo.Alloc) (k : Nat) :
    ∃ (k' : Nat) (μ' : Heap) (v : Val), BoCa.BoLo.ARun (ℍ := ℍ) Al k μ (substAll γ e) k' μ' (.val v) := by
  have hwp := fundamentalC_pin (ℍ := ℍ) hPin h δ γ ls ρ hδ hγ
  obtain ⟨-, -, -, -, -, v, μ₀, μ', -, -, -, -, -, h0, -, -, ⟨k', hrun⟩, -⟩ :=
    hwp ρf fρ ps h1 h2 h3 h4 Al k
  obtain rfl : μ₀ = μ := ResU.Lower.functional h0 hμ
  exact ⟨k', μ', v, hrun⟩

/-- **No stuck state, under `PinLaw`.** -/
theorem adequacyD_pin_safe (hPin : PinLaw (ℍ := ℍ)) {e : Expr}
    (h : CDerivesP LifeCtx.empty [] e (.comp (.ret .unit)))
    {μ₁ : Heap} {e₁ : Expr} (hs : Steps Adequacy.emptyMem e μ₁ e₁) :
    IsVal e₁ ∨ ∃ μ₂ e₂, Step1 μ₁ e₁ μ₂ e₂ := by
  cases adequacyD_pin hPin h hs with
  | refl => exact .inl Val.unit.2
  | more h _ => exact .inr ⟨_, _, h⟩

end BoCa.Fig16.LogRel.Core

end
