import Paper.S1_Syntax.Definitions
import Support.Syntax.Terms
import Support.Dynamics.Host

/-!
# Support — Dynamics — Arrays  `[spec §9]`

The terms the array steps of the machine produce. An array is the value `(ℓ, n)`: a base
location and a length `n : I32`; its `i`-th leaf is the location `ℓ + i`.

- `tab (c, f)` places `len(c)` cells holding `()` at fresh consecutive locations and continues
  as `tabFill`, which stores `f i` in the `i`-th cell and returns the array.
- `idx ((ℓ, n), i)` answers `idxAns ℓ n i`: `inj₁ (ℓ + i)` when `i < n` (unsigned), else `inj₂ ()`.
- `split ((ℓ, n), i)` answers `splitAns ℓ n i`: `inj₁ ((ℓ, i), (ℓ + i, n − i))` when `i ≤ n`
  (unsigned), else `inj₂ (ℓ, n)`. The machine subtracts, so every host splits alike.
- `drop (f, (ℓ, n))` continues as `dropFill`, which frees each cell in index order and hands its
  contents to `f`.
- `sliceCopy (dst, (di, (src, (si, len))))` checks `copyOk` and answers `copyAns`: the
  destination, with `inj₂ ()` when it copied the range and `inj₁ ()` when it wrote nothing. The
  write is the machine's (`Heap.copy`, `Paper/S3_Dynamics/Definitions.lean`).

`len(c)` is `c` when `c < 2³¹` and `0` otherwise, so a negative length is the empty array.
-/

namespace BoCa

/-- `len(c)`: the length of the array `tab (c, f)` makes.  `[spec §9]` -/
def arrLen (c : UInt32) : UInt32 := if c < 0x80000000 then c else 0

/-- The array value `(ℓ, n)`.  `[spec §9]` -/
def Val.arr (ℓ : Loc) (n : UInt32) : Val := .pair (.loc ℓ) (.i32 n)

theorem Val.arr_inj {ℓ ℓ' : Loc} {n n' : UInt32} (h : Val.arr ℓ n = Val.arr ℓ' n') :
    ℓ = ℓ' ∧ n = n' := by
  have hv := congrArg Subtype.val h
  simp only [Val.arr, Val.pair, Val.loc, Val.i32, Expr.pair.injEq, Expr.loc.injEq, Expr.prim.injEq,
    Prim.lit.injEq, IntLit.i32.injEq] at hv
  exact hv

/-- `store (ℓ+i) (f i); …; store (ℓ+i+k−1) (f (i+k−1)); (ℓ, n)`.  `[spec §9]` -/
def tabFill (f : Val) (ℓ : Loc) (n : UInt32) : Nat → Nat → Expr
  | _, 0 => .val (Val.arr ℓ n)
  | i, k + 1 =>
      .seq (.app (.app (.val (.prim .store)) (.val (.loc (ℓ + i))))
              (.app (.val f) (.val (Val.i32 (UInt32.ofNat i)))))
        (tabFill f ℓ n (i + 1) k)

/-- `f (free (ℓ+i)); …; f (free (ℓ+i+k−1)); ()`.  `[spec §9]` -/
def dropFill (f : Val) (ℓ : Loc) : Nat → Nat → Expr
  | _, 0 => .val .unit
  | i, k + 1 =>
      .seq (.app (.val f) (.app (.val (.prim .free)) (.val (.loc (ℓ + i)))))
        (dropFill f ℓ (i + 1) k)

/-- One step of `count (f, (n, (i, s)))`: while `i < len(n)`, apply `f` to `(i, s)` and count on
    from `i + 1`; then answer `s`. The counter is the machine's, so every host counts alike.
    `[spec §16]` -/
def countNext (f : Val) (n i : UInt32) (s : Val) : Expr :=
  if i < arrLen n then
    .app (.val (.prim .count)) (.pair (.val f) (.pair (.val (.i32 n))
      (.pair (.val (.i32 (i + 1))) (.app (.val f) (.val (.pair (.i32 i) s))))))
  else .val s

/-- One step of `count_try (f, (n, (i, s)))`: while `i < len(n)`, apply `f` to `(i, s)`; on
    `inj₁ s′` count on from `i + 1` with `s′`, on `inj₂ e` answer `inj₂ e`; at the bound answer
    `inj₁ s`. The branches bind the step's answer, so `f` is shifted past that binder. The counter
    is the machine's, as `count`'s.  `[spec §16]` -/
def countTryNext (f : Val) (n i : UInt32) (s : Val) : Expr :=
  if i < arrLen n then
    .case (.app (.val f) (.val (.pair (.i32 i) s)))
      (.app (.val (.prim .countTry)) (.pair (.val (f.shift 1 0)) (.pair (.val (.i32 n))
        (.pair (.val (.i32 (i + 1))) (.var 0)))))
      (.inj₂ (.var 0))
  else .val (.inj₁ s)

/-- The continuation of `countTryNext` after the step, at `inj₁ s′`: the loop from `i + 1`. The
shifted step is the step again once the binder is filled. -/
theorem countTry_cont_subst (f : Val) (n i : UInt32) (s' : Val) :
    Expr.subst 0 s' (.app (.val (.prim .countTry)) (.pair (.val (f.shift 1 0)) (.pair (.val (.i32 n))
        (.pair (.val (.i32 i)) (.var 0)))))
      = .app (.val (.prim .countTry))
          (.val (Val.pair f (Val.pair (Val.i32 n) (Val.pair (Val.i32 i) s')))) := by
  have hf : Expr.subst 0 s' ((f.shift 1 0).val) = f.val := by
    rw [Val.val_shift, Expr.subst_shift 0 0 0 s' f.val (Nat.le_refl 0) (Nat.zero_le _),
      Expr.shift_zero]
  simp only [Expr.val, Expr.subst, if_pos, Val.i32] at hf ⊢
  rw [hf]
  rfl

/-- The self-reference `bounded_fix` hands its step at the budget `k`: `inj₁ ()` when the budget
    is spent, else `inj₂ (λx. bounded_fix (s, (k − 1, x)))`.  `[spec §20]` -/
def fixSelf (s : Val) (k : UInt32) : Val :=
  if k = 0 then Val.inj₁ Val.unit
  else Val.inj₂ (Val.lam (.app (.val (.prim .boundedFix)) (.pair (.val (s.shift 1 0))
    (.pair (.val (.i32 (k - 1))) (.var 0)))))

/-- One step of `bounded_fix (s, (k, a))`: the step `s` on its self-reference at the budget `k`
    and the argument. The budget is counted down by the machine, as `count`'s counter is counted
    up.  `[spec §20]` -/
def boundedFixNext (s : Val) (k : UInt32) (a : Val) : Expr :=
  .app (.val s) (.val (.pair (fixSelf s k) a))

/-- The self-reference `unbounded_fix` hands its step, `d` calls deep, at the limit `m`: `inj₁ ()`
    at the limit, else `inj₂ (λx. unbounded_fix (s, x))` one call deeper.  `[spec §20]` -/
def ufixSelf (m : Nat) (s : Val) (d : Nat) : Val :=
  if m ≤ d then Val.inj₁ Val.unit
  else Val.inj₂ (Val.lam (.app (.val (.prim (.unboundedFix (d + 1))))
    (.pair (.val (s.shift 1 0)) (.var 0))))

/-- One step of `unbounded_fix (s, a)`, `d` calls deep, at the limit `m`: the step `s` on its
    self-reference and the argument.  `[spec §20]` -/
def unboundedFixNext (m : Nat) (s : Val) (d : Nat) (a : Val) : Expr :=
  .app (.val s) (.val (.pair (ufixSelf m s d) a))

/-- `self x` is the unbounded fixed point at `x`: the β-step's substitution. -/
theorem ufixSelf_body_subst (s : Val) (d : Nat) (x : Val) :
    Expr.subst 0 x (.app (.val (.prim (.unboundedFix d))) (.pair (.val (s.shift 1 0)) (.var 0)))
      = .app (.val (.prim (.unboundedFix d))) (.val (Val.pair s x)) := by
  have hs : Expr.subst 0 x ((s.shift 1 0).val) = s.val := by
    rw [Val.val_shift, Expr.subst_shift 0 0 0 x s.val (Nat.le_refl 0) (Nat.zero_le _),
      Expr.shift_zero]
  simp only [Expr.val, Expr.subst, if_pos] at hs ⊢
  rw [hs]
  rfl

/-- `self x` is the fixed point at `x`: the β-step's substitution. -/
theorem fixSelf_body_subst (s : Val) (j : UInt32) (x : Val) :
    Expr.subst 0 x (.app (.val (.prim .boundedFix)) (.pair (.val (s.shift 1 0))
        (.pair (.val (.i32 j)) (.var 0))))
      = .app (.val (.prim .boundedFix)) (.val (Val.pair s (Val.pair (Val.i32 j) x))) := by
  have hs : Expr.subst 0 x ((s.shift 1 0).val) = s.val := by
    rw [Val.val_shift, Expr.subst_shift 0 0 0 x s.val (Nat.le_refl 0) (Nat.zero_le _),
      Expr.shift_zero]
  simp only [Expr.val, Expr.subst, if_pos, Val.i32] at hs ⊢
  rw [hs]
  rfl

/-- The answer of `idx ((ℓ, n), i)`: the `i`-th leaf when `i < n`, unsigned; else `inj₂ ()`.
    `[spec §9]` -/
def idxAns (ℓ : Loc) (n i : UInt32) : Val :=
  if i < n then .inj₁ (.loc (ℓ + i.toNat)) else .inj₂ .unit

/-- The answer of `split ((ℓ, n), i)`: the parts `(ℓ, i)` and `(ℓ + i, n − i)` when `i ≤ n`,
    unsigned; else the family back.  `[spec §9]` -/
def splitAns (ℓ : Loc) (n i : UInt32) : Val :=
  if i ≤ n then .inj₁ (.pair (Val.arr ℓ i) (Val.arr (ℓ + i.toNat) (n - i))) else .inj₂ (Val.arr ℓ n)

/-- The bounds of `sliceCopy (dst, (di, (src, (si, len))))`, `dst` of length `nd` and `src` of
    length `ns`, on mathematical integers: `0 ≤ di`, `0 ≤ si`, `0 ≤ len`, `di + len ≤ nd` and
    `si + len ≤ ns`, with `di + len` and `si + len` at most `2³¹ − 1`. An `i32` is non-negative
    when its bits are below `2³¹`, and nothing wraps: the sums are of naturals.  `[spec §74]` -/
def copyOk (nd di ns si len : UInt32) : Bool :=
  decide (di.toNat < 2 ^ 31) && decide (si.toNat < 2 ^ 31) && decide (len.toNat < 2 ^ 31) &&
  decide (di.toNat + len.toNat < 2 ^ 31) && decide (si.toNat + len.toNat < 2 ^ 31) &&
  decide (di.toNat + len.toNat ≤ nd.toNat) && decide (si.toNat + len.toNat ≤ ns.toNat)

/-- The argument `(dst, (di, (src, (si, len))))` of `sliceCopy`, `dst` the array `(ℓd, nd)` and
    `src` the array `(ℓs, ns)`.  `[spec §74]` -/
def copyArg (ℓd : Loc) (nd di : UInt32) (ℓs : Loc) (ns si len : UInt32) : Val :=
  .pair (Val.arr ℓd nd) (.pair (.i32 di) (.pair (Val.arr ℓs ns) (.pair (.i32 si) (.i32 len))))

/-- The answer of `sliceCopy`: the destination back, with `inj₂ ()` in range and `inj₁ ()`
    otherwise.  `[spec §74]` -/
def copyAns (ℓd : Loc) (nd di ns si len : UInt32) : Val :=
  .pair (Val.arr ℓd nd) (if copyOk nd di ns si len then .inj₂ .unit else .inj₁ .unit)

end BoCa
