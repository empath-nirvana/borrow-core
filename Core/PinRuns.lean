import Core.Stdio
import Core.Unbounded

/-!
# Core — runs of real programs under `PinLaw`  `[spec §11, §20, §29]`

`adequacyD_pin` is about a closed program of type `F 1`. This file has the same under `PinLaw` for
the programs the checker accepts: at any persistent result (`adequacyD_obs_pin`), with externs that
meet their contracts (`externs_every_run_pin`), and with externs until the input ends
(`externs_loop_every_run_pin`). Each is its unconditional counterpart's proof, from
`fundamentalC_pin` in place of `fundamentalC`.

With `unbounded_of_values` (`Core/Unbounded.lean`), each gives safety on the machine with no limit
under `PinLaw` at every limit: `unbounded_safe_obs_pin` here, and `IORun.unbounded_pin` and
`IORun.loop_unbounded_pin` in `Frontend/Check/Externs.lean`.
-/

noncomputable section

namespace BoCa.Fig16.LogRel.Core
open BoCa
open BoCa.Fig16
open BoCa.Fig16.BoLo
open BoCa.BoLo (Heap Steps Step1 Head Kont)
open BoCa.Lifetime (LSub LifeCtx LifeVar)

section
variable {ℍ : BoCa.Host} [BoCa.HostIs ℍ]

/-- Every run of a computation in the relation at `F A`, `A` persistent, from an environment that
meets its context at the empty memory, continues to a value at the empty memory. -/
theorem every_run_of_sem {Γ : Ctx VTy} {e : Expr} {A : VTy} (hA : A.Persistent)
    (h : SemC (ℍ := ℍ) LifeCtx.empty Γ e (.ret A)) {γ : List Val}
    (hγ : gDenC (ℍ := ℍ) [] LSub.empty Γ γ PMap.empty) {μ₁ : Heap} {e₁ : Expr}
    (hs : Steps (ℍ := ℍ) Adequacy.emptyMem (substAll γ e) μ₁ e₁) :
    ∃ v : Val, Steps (ℍ := ℍ) μ₁ e₁ Adequacy.emptyMem (.val v) ∧
      ∃ ls δ, vC true A ls δ v PMap.empty := by
  have hwp := h LSub.empty γ [] PMap.empty Adequacy.models_empty hγ
  have hwp' : wpTS (ℍ := ℍ) [] (substAll γ e)
      (fun _ v => Fig16.BoLo.pure (∃ ls δ, vC true A ls δ v PMap.empty)) PMap.empty := by
    refine wpTS_mono (fun ls v ρ hv => ?_) PMap.empty hwp
    obtain rfl := vP_empty_of_persistent hA hv
    exact ⟨rfl, ls, LSub.empty, hv⟩
  exact theorem32D _ _ hwp' hs

/-- **Adequacy on every run under `PinLaw`, at any persistent result**: every run of a closed
`CDerivesP` computation of `F A` continues to a value at the empty memory.  `[spec §29]` -/
theorem adequacyD_obs_pin (hPin : PinLaw (ℍ := ℍ)) {e : Expr} {A : VTy} (hA : A.Persistent)
    (h : CDerivesP LifeCtx.empty [] e (.comp (.ret A))) {μ₁ : Heap} {e₁ : Expr}
    (hs : Steps (ℍ := ℍ) Adequacy.emptyMem e μ₁ e₁) :
    ∃ v : Val, Steps (ℍ := ℍ) μ₁ e₁ Adequacy.emptyMem (.val v) := by
  have he : substAll [] e = e := Adequacy.psub_nil 0 e
  obtain ⟨v, hv, -⟩ := every_run_of_sem hA (fundamentalC_pin hPin h) (gDenC_nil _ _)
    (he.symm ▸ hs)
  exact ⟨v, hv⟩

/-- `externs_every_run` under `PinLaw`.  `[spec §11, §29]` -/
theorem externs_every_run_pin (hPin : PinLaw (ℍ := ℍ)) {Γ : Ctx VTy} {e : Expr} {R : VTy}
    (h : CDerivesP LifeCtx.empty Γ e (.comp (.arr bytesTy (.ret R)))) (hR : R.Persistent)
    {γ : List Val} (hγ : ExternsMeet (ℍ := ℍ) Γ γ) {inp : Val} (hin : BytesV inp)
    {μ₁ : Heap} {e₁ : Expr}
    (hs : Steps (ℍ := ℍ) Adequacy.emptyMem (.app (substAll γ e) (.val inp)) μ₁ e₁) :
    ∃ v : Val, Steps (ℍ := ℍ) μ₁ e₁ Adequacy.emptyMem (.val v) := by
  have hsem := fundamentalC_pin hPin h LSub.empty γ [] PMap.empty Adequacy.models_empty
    (gDenC_of_meets hγ [] LSub.empty)
  have hwp := hsem inp PMap.empty PMap.empty (vC_bytes_iff.mpr ⟨rfl, hin⟩)
    (ResU.comp_empty_right _)
  have hwp' : wpTS (ℍ := ℍ) [] (.app (substAll γ e) (.val inp))
      (fun _ _ => Fig16.BoLo.pure True) PMap.empty := by
    refine wpTS_mono (fun ls v ρ hv => ?_) PMap.empty hwp
    obtain rfl := vP_empty_of_persistent hR hv
    exact ⟨rfl, trivial⟩
  obtain ⟨v, hv, -⟩ := theorem32D _ _ hwp' hs
  exact ⟨v, hv⟩

/-- `d_ioLoop` in the extended judgment.  `[spec §11, §29]` -/
theorem d_ioLoopP {Γ : Ctx VTy} {N : Expr} {R R' : VTy}
    (h : CDerivesP LifeCtx.empty Γ (.val (.lam N)) (.comp (.arr bytesTy (.ret (.thunk (.loop R R'))))))
    (bs : List UInt8) (n : ℕ) :
    CDerivesP LifeCtx.empty Γ (ioLoopE N bs n) (.comp (.ret (.sum R R'))) :=
  .bind (splitP_left_all Γ)
    (.ret (.lolliE (splitP_right_all Γ) (.ofC (d_bytesVal (kill_dead Γ) bs)) (.thunkV rfl h)))
    (.ofC (d_driveL R R' n (kill_dead Γ)))

/-- `externs_loop_every_run` under `PinLaw`.  `[spec §11, §29]` -/
theorem externs_loop_every_run_pin (hPin : PinLaw (ℍ := ℍ)) {Γ : Ctx VTy} {N : Expr} {R R' : VTy}
    (h : CDerivesP LifeCtx.empty Γ (.val (.lam N)) (.comp (.arr bytesTy (.ret (.thunk (.loop R R'))))))
    (hR : R.Persistent) (hR' : R'.Persistent) {γ : List Val} (hγ : ExternsMeet (ℍ := ℍ) Γ γ)
    (bs : List UInt8) (n : ℕ) {μ₁ : Heap} {e₁ : Expr}
    (hs : Steps (ℍ := ℍ) Adequacy.emptyMem (substAll γ (ioLoopE N bs n)) μ₁ e₁) :
    ∃ v : Val, Steps (ℍ := ℍ) μ₁ e₁ Adequacy.emptyMem (.val v) := by
  have hS : (VTy.sum R R').Persistent := by
    simp only [VTy.Persistent, VTy.persistent, Bool.and_eq_true]; exact ⟨hR, hR'⟩
  obtain ⟨v, hv, -⟩ := every_run_of_sem hS (fundamentalC_pin hPin (d_ioLoopP h bs n))
    (gDenC_of_meets hγ [] LSub.empty) hs
  exact ⟨v, hv⟩

end

/-- **Safety with no limit under `PinLaw`, at any persistent result.**  `[spec §20, §29]` -/
theorem unbounded_safe_obs_pin {ℍ : Host} (hPin : ∀ m, @PinLaw (ℍ.withLimit m) ⟨⟩) {e : Expr}
    {A : VTy} (hA : A.Persistent) (h : CDerivesP LifeCtx.empty [] e (.comp (.ret A)))
    {μ₁ : Heap} {e₁ : Expr} (hs : StepsU ℍ Adequacy.emptyMem e μ₁ e₁) :
    (∃ v : Val, e₁ = .val v ∧ μ₁ = Adequacy.emptyMem) ∨ ∃ μ₂ e₂, StepU ℍ μ₁ e₁ μ₂ e₂ :=
  unbounded_of_values (fun m _ _ hs =>
    @adequacyD_obs_pin (ℍ.withLimit m) ⟨⟩ (hPin m) _ _ hA h _ _ hs) hs

end BoCa.Fig16.LogRel.Core
