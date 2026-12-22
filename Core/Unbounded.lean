import Core.Demonic
import Core.PinFundamental
import Core.EffPrograms

/-!
# Core — the machine with no limit  `[spec §20]`

`unbounded_fix` stops at the host's limit, and every theorem over a host is at a finite one. This
file is about the machine a program runs on, which has none.

`StepU`, a step of that machine, is a step every host takes once its limit is large enough: at
`unbounded_fix` the self-reference is always the next call (`stepU_unboundedFix`), and every other
step does not read the limit (`stepU_of_step1`). A run of it is a run at a large enough limit
(`StepsU.eventually`), with the same terms and memories. So what holds of every run at every limit
holds of every run with none: `unbounded_safe`.

A program that uses `unbounded_fix` need not finish. It never gets stuck, and where it finishes it
finishes as adequacy says, at a value and the empty memory. `unbounded_safe` is this at `F 1`,
`unbounded_safe_obs` at any result a program can print, and `unbounded_of_values` for any term whose
runs at every limit are known to end: `IORun.unbounded` (`Frontend/Check/Externs.lean`) is that at a
`main` with externs.
-/

noncomputable section

variable {ℍ : BoCa.Host}

namespace BoCa.Fig16.LogRel.Core
open BoCa
open BoCa.Fig16
open BoCa.Fig16.BoLo
open BoCa.BoLo (Heap Steps Step1 Head Kont)
open BoCa.Lifetime (LSub LifeCtx LifeVar)

/-- The host `ℍ` at the limit `m`. -/
def _root_.BoCa.Host.withLimit (ℍ : Host) (m : Nat) : Host := { ℍ with fixLimit := m }

/-- `Head`, `Step1` and `Steps` at the host `ℍ` with the limit `m`. The host is named, not found by
instance search. -/
abbrev HeadAt (ℍ : Host) (m : Nat) := @Head (ℍ.withLimit m) ⟨⟩
abbrev Step1At (ℍ : Host) (m : Nat) := @Step1 (ℍ.withLimit m) ⟨⟩
abbrev StepsAt (ℍ : Host) (m : Nat) := @Steps (ℍ.withLimit m) ⟨⟩

/-- **A step of the machine with no limit**: every host with a large enough limit takes it. -/
def StepU (ℍ : Host) (μ : Heap) (e : Expr) (μ' : Heap) (e' : Expr) : Prop :=
  ∃ m₀, ∀ m, m₀ ≤ m → Step1At ℍ m μ e μ' e'

inductive StepsU (ℍ : Host) : Heap → Expr → Heap → Expr → Prop where
  | refl (μ : Heap) (e : Expr) : StepsU ℍ μ e μ e
  | more {μ μ₁ μ' : Heap} {e e₁ e' : Expr} (h : StepU ℍ μ e μ₁ e₁) (t : StepsU ℍ μ₁ e₁ μ' e') :
      StepsU ℍ μ e μ' e'

/-- **`unbounded_fix` always goes on**: its step gets the next call, at every depth. -/
theorem stepU_unboundedFix (K : Kont) (μ : Heap) (s : Val) (d : Nat) (a : Val) :
    StepU ℍ μ (K.plug (unboundedFixE d s a)) μ
      (K.plug (.app (.val s) (.val (Val.pair (Val.inj₂ (Val.lam
        (.app (.val (.prim (.unboundedFix (d + 1)))) (.pair (.val (s.shift 1 0)) (.var 0))))) a)))) := by
  refine ⟨d + 1, fun m hm => ?_⟩
  have : HostIs (ℍ.withLimit m) := ⟨⟩
  refine ⟨K, _, _, rfl, ?_, .unboundedFix μ s d a⟩
  have : ¬ (ℍ.withLimit m).fixLimit ≤ d := by show ¬ m ≤ d; omega
  simp only [unboundedFixNext, ufixSelf, if_neg this]

/-- A head step at one limit is one with none, or is at a spent `unbounded_fix`. -/
theorem head_limit {m : Nat} {μ μ' : Heap} {a a' : Expr}
    (h : HeadAt ℍ m μ a μ' a') :
    (∃ d s x, a = unboundedFixE d s x) ∨ ∀ m', HeadAt ℍ m' μ a μ' a' := by
  cases h with
  | unboundedFix s d x => exact .inl ⟨d, s, x, rfl⟩
  | beta => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .beta _ _ _
  | alloc v ℓ h => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .alloc _ v ℓ h
  | free ℓ v h => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .free _ ℓ v h
  | load ℓ v h => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .load _ ℓ v h
  | store ℓ v w h => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .store _ ℓ v w h
  | seq => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .seq _ _
  | letpair => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .letpair _ _ _ _
  | case₁ => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .case₁ _ _ _ _
  | case₂ => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .case₂ _ _ _ _
  | host op v r h => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .host _ op v r (by cases op <;> exact h)
  | tab c f ℓ h => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .tab _ c f ℓ h
  | idx => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .idx _ _ _ _
  | split => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .split _ _ _ _
  | sliceCopy ℓd nd di ℓs ns si len h => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .sliceCopy _ ℓd nd di ℓs ns si len h
  | drop => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .drop _ _ _ _
  | count => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .count _ _ _ _ _
  | countTry => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .countTry _ _ _ _ _
  | boundedFix => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .boundedFix _ _ _ _
  | iterate => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .iterate _ _ _
  | hret => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .hret _ _ _ _ _ _
  | hop n i qs hr hs c v K hc hK => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .hop _ n i qs hr hs c v K hc hK
  | cancelTo n qs hr hs k K hK => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .cancelTo _ n qs hr hs k K hK
  | hunwind n i qs hr hs c v K hc hK => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .hunwind _ n i qs hr hs c v K hc hK
  | uthen => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .uthen _ _ _ _
  | ufin N D n i v K hn hK => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .ufin _ N D n i v K hn hK
  | ufinC N D err K hK => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .ufinC _ N D err K hK
  | cfret => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .cfret _ _ _
  | cferr err k j w K hm hK => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .cferr _ err k j w K hm hK
  | cfcancel err err' K hK => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .cfcancel _ err err' K hK
  | cancel K hK => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .cancel _ K hK
  | creraise E K hK => exact .inr fun m' => haveI : HostIs (ℍ.withLimit m') := ⟨⟩; .creraise _ E K hK

/-- Where some limit steps, the machine with none does. -/
theorem stepU_of_step1 {m : Nat} {μ μ' : Heap} {e e' : Expr}
    (h : Step1At ℍ m μ e μ' e') : ∃ μ₂ e₂, StepU ℍ μ e μ₂ e₂ := by
  obtain ⟨K, a, a', rfl, rfl, hh⟩ := h
  rcases head_limit hh with ⟨d, s, x, rfl⟩ | hall
  · exact ⟨_, _, stepU_unboundedFix K μ s d x⟩
  · exact ⟨_, _, 0, fun m' _ => ⟨K, a, a', rfl, rfl, hall m'⟩⟩

/-- **A run with no limit is a run at every large enough one**, with the same terms. -/
theorem StepsU.eventually {μ μ' : Heap} {e e' : Expr} (h : StepsU ℍ μ e μ' e') :
    ∃ m₀, ∀ m, m₀ ≤ m → StepsAt ℍ m μ e μ' e' := by
  induction h with
  | refl μ e => exact ⟨0, fun m _ => @Steps.refl (ℍ.withLimit m) ⟨⟩ μ e⟩
  | more s _ ih =>
      obtain ⟨m₁, h₁⟩ := s
      obtain ⟨m₂, h₂⟩ := ih
      exact ⟨max m₁ m₂, fun m hm => @Steps.more (ℍ.withLimit m) ⟨⟩ _ _ _ _ _ _ (h₁ m (le_trans (le_max_left _ _) hm))
        (h₂ m (le_trans (le_max_right _ _) hm))⟩

/-- **With no limit, no run goes wrong**, if at every limit every run finishes at `()` and the
empty memory: a state the machine reaches is that one, or steps. -/
theorem unbounded_of_limits {e : Expr}
    (h : ∀ m {μ₁ : Heap} {e₁ : Expr}, StepsAt ℍ m Adequacy.emptyMem e μ₁ e₁ →
      StepsAt ℍ m μ₁ e₁ Adequacy.emptyMem (.val .unit))
    {μ₁ : Heap} {e₁ : Expr} (hs : StepsU ℍ Adequacy.emptyMem e μ₁ e₁) :
    (e₁ = .val .unit ∧ μ₁ = Adequacy.emptyMem) ∨ ∃ μ₂ e₂, StepU ℍ μ₁ e₁ μ₂ e₂ := by
  obtain ⟨m, hm⟩ := hs.eventually
  cases h m (hm m le_rfl) with
  | refl => exact .inl ⟨rfl, rfl⟩
  | more s _ => exact .inr (stepU_of_step1 s)

/-- **With no limit, no run goes wrong**, if at every limit every run ends at a value and the empty
memory: a state the machine reaches is such an end, or steps.  `[spec §20]` -/
theorem unbounded_of_values {e : Expr}
    (h : ∀ m {μ₁ : Heap} {e₁ : Expr}, StepsAt ℍ m Adequacy.emptyMem e μ₁ e₁ →
      ∃ v : Val, StepsAt ℍ m μ₁ e₁ Adequacy.emptyMem (.val v))
    {μ₁ : Heap} {e₁ : Expr} (hs : StepsU ℍ Adequacy.emptyMem e μ₁ e₁) :
    (∃ v : Val, e₁ = .val v ∧ μ₁ = Adequacy.emptyMem) ∨ ∃ μ₂ e₂, StepU ℍ μ₁ e₁ μ₂ e₂ := by
  obtain ⟨m, hm⟩ := hs.eventually
  obtain ⟨v, hv⟩ := h m (hm m le_rfl)
  cases hv with
  | refl => exact .inl ⟨v, rfl, rfl⟩
  | more s _ => exact .inr (stepU_of_step1 s)

/-- **Safety with no limit, at any persistent result**: a closed program of type `F A` never gets
stuck, and leaves nothing in memory where it finishes. It uses no named assumption.
`[spec §20]` -/
theorem unbounded_safe_obs {e : Expr} {A : VTy} (hA : A.Persistent)
    (h : CDerives LifeCtx.empty [] e (.comp (.ret A)))
    {μ₁ : Heap} {e₁ : Expr} (hs : StepsU ℍ Adequacy.emptyMem e μ₁ e₁) :
    (∃ v : Val, e₁ = .val v ∧ μ₁ = Adequacy.emptyMem) ∨ ∃ μ₂ e₂, StepU ℍ μ₁ e₁ μ₂ e₂ :=
  unbounded_of_values (fun m _ _ hs =>
    let ⟨v, hv, _⟩ := @EffPrograms.adequacyD_obs (ℍ.withLimit m) ⟨⟩ _ _ hA h _ _ hs
    ⟨v, hv⟩) hs

/-- **Safety with no limit**: a closed program of type `F 1` never gets stuck, and leaves nothing
in memory where it finishes. It uses no named assumption.  `[spec §20]` -/
theorem unbounded_safe {e : Expr} (h : CDerives LifeCtx.empty [] e (.comp (.ret .unit)))
    {μ₁ : Heap} {e₁ : Expr} (hs : StepsU ℍ Adequacy.emptyMem e μ₁ e₁) :
    (e₁ = .val .unit ∧ μ₁ = Adequacy.emptyMem) ∨ ∃ μ₂ e₂, StepU ℍ μ₁ e₁ μ₂ e₂ :=
  unbounded_of_limits (fun m _ _ hs => @adequacyD (ℍ.withLimit m) ⟨⟩ _ h _ _ hs) hs

/-- The same for the extended judgment, under `PinLaw` at every limit.  `[spec §20, §29]` -/
theorem unbounded_safe_pin (hPin : ∀ m, @PinLaw (ℍ.withLimit m) ⟨⟩) {e : Expr}
    (h : CDerivesP LifeCtx.empty [] e (.comp (.ret .unit)))
    {μ₁ : Heap} {e₁ : Expr} (hs : StepsU ℍ Adequacy.emptyMem e μ₁ e₁) :
    (e₁ = .val .unit ∧ μ₁ = Adequacy.emptyMem) ∨ ∃ μ₂ e₂, StepU ℍ μ₁ e₁ μ₂ e₂ :=
  unbounded_of_limits (fun m _ _ hs => @adequacyD_pin (ℍ.withLimit m) ⟨⟩ (hPin m) _ h _ _ hs) hs

end BoCa.Fig16.LogRel.Core
