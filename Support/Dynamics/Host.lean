import Paper.S1_Syntax.Definitions
import Support.Syntax.Terms
import Support.Dynamics.Floats

/-!
# Support — Dynamics — Host  `[spec §8]`

The host that applies §8's integer operations. `Host` gives each operation a Lean function of
its stated type, so every host is well sorted by construction; `Host.call` decodes an argument
value, applies the function and encodes the result. The machine's host step
(`BoLo.Head.host`) is `Host.call`, so the machine is deterministic at each host. Nothing about
arithmetic is proved.

The host is threaded as `{ℍ : Host} [HostIs ℍ]`. `HostIs ℍ` carries no data; its `outParam`
lets instance search find the host from the local instance, and a section variable
`variable {ℍ : Host} [HostIs ℍ]` is included in exactly the declarations whose statements
mention the machine. There is no global instance, so every theorem over the machine holds at
every host.

`wasmHost` is one host: the language's operations (SPEC §8, §37) on `UInt32`/`UInt64`, as
bit-vectors, with the canonical NaN where an arithmetic float operation answers a NaN. It is used
by the interpreter (`eval`) and by kernel-checked runs of programs only. `wasmHostAt r` is the
same host resolving those NaNs by `r`. `Host.Conforms` says what every implementation of the
operations must be: `wasmHost` at every operation, up to the sign and payload of those NaNs.

Encodings of results: a literal is `Prim.lit`; a test answers `inj₁ ()` for false and
`inj₂ ()` for true (the `1 ⊕ 1` booleans of `Core/Folds.lean`); a partial operation answers
`inj₁ n`, or `inj₂ ()` where the operation has no answer.
-/

namespace BoCa

/-- An implementation of §8's operations, one function per operation at its type.  `[spec §8]` -/
structure Host where
  bin32   : BinOp → UInt32 → UInt32 → UInt32
  bin64   : BinOp → UInt64 → UInt64 → UInt64
  div32   : DivOp → UInt32 → UInt32 → Option UInt32
  div64   : DivOp → UInt64 → UInt64 → Option UInt64
  un32    : UnOp → UInt32 → UInt32
  un64    : UnOp → UInt64 → UInt64
  eqz32   : UInt32 → Bool
  eqz64   : UInt64 → Bool
  rel32   : RelOp → UInt32 → UInt32 → Bool
  rel64   : RelOp → UInt64 → UInt64 → Bool
  wrap    : UInt64 → UInt32
  extendS : UInt32 → UInt64
  extendU : UInt32 → UInt64
  extend32S : UInt64 → UInt64
  wrap8   : UInt32 → UInt8
  extend8U : UInt8 → UInt32
  /-- The float operations of §37, on the floats' bits. -/
  fbin    : (f : FWidth) → FBinOp → f.width.bits → f.width.bits → f.width.bits
  fun1    : (f : FWidth) → FUnOp → f.width.bits → f.width.bits
  frel    : (f : FWidth) → FRelOp → f.width.bits → f.width.bits → Bool
  convert : (f : FWidth) → (i : IWidth) → Sx → i.width.bits → f.width.bits
  trunc   : (i : IWidth) → (f : FWidth) → Sx → f.width.bits → Option i.width.bits
  truncSat : (i : IWidth) → (f : FWidth) → Sx → f.width.bits → i.width.bits
  demote  : UInt64 → UInt32
  promote : UInt32 → UInt64
  /-- The depth at which `unbounded_fix` stops. Every theorem over a host is at a finite limit;
  the machine with no limit is what the hosts agree on once the limit is large enough
  (`Core/Unbounded.lean`).  `[spec §20]` -/
  fixLimit : Nat

/-- The machine runs at the host `ℍ`.  `[spec §8]` -/
class HostIs (ℍ : outParam Host) : Prop where
  intro ::

namespace Val

/-- `i32[n]` as a value.  `[spec §8]` -/
def i32 (n : UInt32) : Val := ⟨.prim (.lit (.i32 n)), .prim⟩

/-- `i64[n]` as a value.  `[spec §8]` -/
def i64 (n : UInt64) : Val := ⟨.prim (.lit (.i64 n)), .prim⟩

/-- `u8[n]` as a value.  `[spec §8]` -/
def u8 (n : UInt8) : Val := ⟨.prim (.lit (.u8 n)), .prim⟩

/-- `f32[n]` as a value: the float of bits `n`.  `[spec §37]` -/
def f32 (n : UInt32) : Val := ⟨.prim (.lit (.f32 n)), .prim⟩

/-- `f64[n]` as a value: the float of bits `n`.  `[spec §37]` -/
def f64 (n : UInt64) : Val := ⟨.prim (.lit (.f64 n)), .prim⟩

/-- `u32[n]` as a value: the unsigned 32-bit integer of bits `n`.  `[spec §73]` -/
def u32 (n : UInt32) : Val := ⟨.prim (.lit (.u32 n)), .prim⟩

/-- `u64[n]` as a value: the unsigned 64-bit integer of bits `n`.  `[spec §73]` -/
def u64 (n : UInt64) : Val := ⟨.prim (.lit (.u64 n)), .prim⟩

/-- The literal of width `w` of bits `n`.  `[spec §8, §37, §73]` -/
def ofBits : (w : Width) → w.bits → Val
  | .w32, n => .i32 n
  | .w64, n => .i64 n
  | .w8, n => .u8 n
  | .f32, n => .f32 n
  | .f64, n => .f64 n
  | .u32, n => .u32 n
  | .u64, n => .u64 n

/-- `v` is a literal of width `w`: the values of `I32`, `I64`, `U8`, `F32`, `F64`, `U32` and
    `U64`.  `[spec §8, §37, §73]` -/
def IsInt : Width → Val → Prop
  | .w32, v => ∃ n, v = .i32 n
  | .w64, v => ∃ n, v = .i64 n
  | .w8, v => ∃ n, v = .u8 n
  | .f32, v => ∃ n, v = .f32 n
  | .f64, v => ∃ n, v = .f64 n
  | .u32, v => ∃ n, v = .u32 n
  | .u64, v => ∃ n, v = .u64 n

theorem IsInt.val {w : Width} {v : Val} (h : v.IsInt w) : ∃ c, v.1 = .prim (.lit c) := by
  cases w <;> obtain ⟨n, rfl⟩ := h <;> exact ⟨_, rfl⟩

theorem isInt_iff {w : Width} {v : Val} : v.IsInt w ↔ ∃ n, v = ofBits w n := by
  cases w <;> rfl

/-- A boolean at `1 ⊕ 1`: `inj₁ ()` is false, `inj₂ ()` is true.  `[spec §8]` -/
def bool (b : Bool) : Val := if b then .inj₂ .unit else .inj₁ .unit

/-- A partial result at `I ⊕ 1`: `inj₁ v`, or `inj₂ ()` where there is no answer.  `[spec §8]` -/
def opt (o : Option Val) : Val :=
  match o with
  | some v => .inj₁ v
  | none   => .inj₂ .unit

end Val

/-- The literal an expression is, if it is one.  `[spec §8]` -/
def Expr.lit? : Expr → Option IntLit
  | .prim (.lit c) => some c
  | _ => none

/-- The operand of a unary operation at width `w`.  `[spec §8]` -/
def Expr.arg32? (e : Expr) : Option UInt32 :=
  match e.lit? with
  | some (.i32 n) => some n
  | _ => none

def Expr.arg64? (e : Expr) : Option UInt64 :=
  match e.lit? with
  | some (.i64 n) => some n
  | _ => none

def Expr.arg8? (e : Expr) : Option UInt8 :=
  match e.lit? with
  | some (.u8 n) => some n
  | _ => none

/-- The operand of an operation at width `w`, by its bits.  `[spec §8, §37, §73]` -/
def Expr.argAt? : (w : Width) → Expr → Option w.bits
  | .w32, e => e.arg32?
  | .w64, e => e.arg64?
  | .w8, e => e.arg8?
  | .f32, e => match e.lit? with
    | some (.f32 n) => some n
    | _ => none
  | .f64, e => match e.lit? with
    | some (.f64 n) => some n
    | _ => none
  | .u32, e => match e.lit? with
    | some (.u32 n) => some n
    | _ => none
  | .u64, e => match e.lit? with
    | some (.u64 n) => some n
    | _ => none

/-- The operands of a binary operation at width `w`.  `[spec §37]` -/
def Expr.argsAt? (w : Width) : Expr → Option (w.bits × w.bits)
  | .pair a b => do pure (← a.argAt? w, ← b.argAt? w)
  | _ => none

theorem Expr.argAt?_ofBits (w : Width) (n : w.bits) : (Val.ofBits w n).1.argAt? w = some n := by
  cases w <;> rfl

/-- The operands of a binary operation: a pair of literals of one width.  `[spec §8]` -/
def Expr.args32? : Expr → Option (UInt32 × UInt32)
  | .pair a b => do pure (← a.arg32?, ← b.arg32?)
  | _ => none

def Expr.args64? : Expr → Option (UInt64 × UInt64)
  | .pair a b => do pure (← a.arg64?, ← b.arg64?)
  | _ => none

/-- Apply a host operation to an argument value. `none` when the argument is not of the
    operation's shape; a typed program never reaches that case. The grouped integer operations
    at `w8`, `f32` and `f64` have no argument shape: a byte has no arithmetic, and a float has
    its own operations. At `u32` and `u64` the grouped operations are the host's 32- and 64-bit
    families on the same bits (§73). `reinterpret`, `reinterpret_u` and `reinterpret_s` keep the
    bits.  `[spec §8, §37, §73]` -/
def Host.call (H : Host) : HostOp → Val → Option Val
  | .bin .w32 o, v => v.1.args32?.map fun (a, b) => .i32 (H.bin32 o a b)
  | .bin .w64 o, v => v.1.args64?.map fun (a, b) => .i64 (H.bin64 o a b)
  | .div .w32 o, v => v.1.args32?.map fun (a, b) => .opt ((H.div32 o a b).map .i32)
  | .div .w64 o, v => v.1.args64?.map fun (a, b) => .opt ((H.div64 o a b).map .i64)
  | .un .w32 o,  v => v.1.arg32?.map fun a => .i32 (H.un32 o a)
  | .un .w64 o,  v => v.1.arg64?.map fun a => .i64 (H.un64 o a)
  | .eqz .w32,   v => v.1.arg32?.map fun a => .bool (H.eqz32 a)
  | .eqz .w64,   v => v.1.arg64?.map fun a => .bool (H.eqz64 a)
  | .rel .w32 o, v => v.1.args32?.map fun (a, b) => .bool (H.rel32 o a b)
  | .rel .w64 o, v => v.1.args64?.map fun (a, b) => .bool (H.rel64 o a b)
  | .bin .u32 o, v => (v.1.argsAt? .u32).map fun (a, b) => .u32 (H.bin32 o a b)
  | .bin .u64 o, v => (v.1.argsAt? .u64).map fun (a, b) => .u64 (H.bin64 o a b)
  | .div .u32 o, v => (v.1.argsAt? .u32).map fun (a, b) => .opt ((H.div32 o a b).map .u32)
  | .div .u64 o, v => (v.1.argsAt? .u64).map fun (a, b) => .opt ((H.div64 o a b).map .u64)
  | .un .u32 o,  v => (v.1.argAt? .u32).map fun a => .u32 (H.un32 o a)
  | .un .u64 o,  v => (v.1.argAt? .u64).map fun a => .u64 (H.un64 o a)
  | .eqz .u32,   v => (v.1.argAt? .u32).map fun a => .bool (H.eqz32 a)
  | .eqz .u64,   v => (v.1.argAt? .u64).map fun a => .bool (H.eqz64 a)
  | .rel .u32 o, v => (v.1.argsAt? .u32).map fun (a, b) => .bool (H.rel32 o a b)
  | .rel .u64 o, v => (v.1.argsAt? .u64).map fun (a, b) => .bool (H.rel64 o a b)
  | .wrap,       v => v.1.arg64?.map fun a => .i32 (H.wrap a)
  | .extend_s,   v => v.1.arg32?.map fun a => .i64 (H.extendS a)
  | .extend_u,   v => v.1.arg32?.map fun a => .i64 (H.extendU a)
  | .extend32_s, v => v.1.arg64?.map fun a => .i64 (H.extend32S a)
  | .wrap8,      v => v.1.arg32?.map fun a => .u8 (H.wrap8 a)
  | .extend8_u,  v => v.1.arg8?.map fun a => .i32 (H.extend8U a)
  | .fbin f o, v => (v.1.argsAt? f.width).map fun (a, b) => .ofBits f.width (H.fbin f o a b)
  | .fun1 f o, v => (v.1.argAt? f.width).map fun a => .ofBits f.width (H.fun1 f o a)
  | .frel f o, v => (v.1.argsAt? f.width).map fun (a, b) => .bool (H.frel f o a b)
  | .convert f i sx, v => (v.1.argAt? i.width).map fun a => .ofBits f.width (H.convert f i sx a)
  | .trunc i f sx, v =>
      (v.1.argAt? f.width).map fun a => .opt ((H.trunc i f sx a).map (.ofBits i.width))
  | .trunc_sat i f sx, v =>
      (v.1.argAt? f.width).map fun a => .ofBits i.width (H.truncSat i f sx a)
  | .demote, v => v.1.argAt? .f64 |>.map fun a => .f32 (H.demote a)
  | .promote, v => v.1.argAt? .f32 |>.map fun a => .f64 (H.promote a)
  | .reinterpret_i .f32, v => v.1.argAt? .f32 |>.map .i32
  | .reinterpret_i .f64, v => v.1.argAt? .f64 |>.map .i64
  | .reinterpret_f .f32, v => v.1.arg32? |>.map .f32
  | .reinterpret_f .f64, v => v.1.arg64? |>.map .f64
  | .reinterpret_u .i32, v => v.1.arg32? |>.map .u32
  | .reinterpret_u .i64, v => v.1.arg64? |>.map .u64
  | .reinterpret_s .i32, v => v.1.argAt? .u32 |>.map .i32
  | .reinterpret_s .i64, v => v.1.argAt? .u64 |>.map .i64
  | .bin .w8 _, _ | .div .w8 _, _ | .un .w8 _, _ | .eqz .w8, _ | .rel .w8 _, _ => none
  | .bin .f32 _, _ | .div .f32 _, _ | .un .f32 _, _ | .eqz .f32, _ | .rel .f32 _, _ => none
  | .bin .f64 _, _ | .div .f64 _, _ | .un .f64 _, _ | .eqz .f64, _ | .rel .f64 _, _ => none

/-! ### The integer operations, on bit-vectors -/

namespace Prim

/-- Leading zeros of the low `w` bits of `n`, counting from bit `w - 1`. -/
def clzN : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, n => if n.testBit w then 0 else clzN w n + 1

/-- Trailing zeros of `n` among its low `w` bits. -/
def ctzN (w n : Nat) : Nat := ((List.range w).takeWhile fun i => !n.testBit i).length

/-- Set bits of `n` among its low `w` bits. -/
def popcntN (w n : Nat) : Nat := (List.range w).countP fun i => n.testBit i

/-- The binary operations on `n`-bit vectors: `+ - *` wrap, and a shift or rotation takes its
amount mod `n`. -/
def bin {n : Nat} : BinOp → BitVec n → BitVec n → BitVec n
  | .add,   a, b => a + b
  | .sub,   a, b => a - b
  | .mul,   a, b => a * b
  | .and,   a, b => a &&& b
  | .or,    a, b => a ||| b
  | .xor,   a, b => a ^^^ b
  | .shl,   a, b => a <<< (b.toNat % n)
  | .shr_s, a, b => a.sshiftRight (b.toNat % n)
  | .shr_u, a, b => a >>> (b.toNat % n)
  | .rotl,  a, b => a.rotateLeft (b.toNat % n)
  | .rotr,  a, b => a.rotateRight (b.toNat % n)

/-- Division and remainder, truncating: `none` at a zero divisor, and at `INT_MIN / -1`. -/
def div {n : Nat} : DivOp → BitVec n → BitVec n → Option (BitVec n)
  | .div_s, a, b =>
      if b = 0 then none
      else if a = BitVec.intMin n ∧ b = BitVec.allOnes n then none
      else some (a.sdiv b)
  | .div_u, a, b => if b = 0 then none else some (a / b)
  | .rem_s, a, b => if b = 0 then none else some (a.srem b)
  | .rem_u, a, b => if b = 0 then none else some (a % b)

def un {n : Nat} : UnOp → BitVec n → BitVec n
  | .clz,        a => BitVec.ofNat n (clzN n a.toNat)
  | .ctz,        a => BitVec.ofNat n (ctzN n a.toNat)
  | .popcnt,     a => BitVec.ofNat n (popcntN n a.toNat)
  | .extend8_s,  a => (a.truncate 8).signExtend n
  | .extend16_s, a => (a.truncate 16).signExtend n

def rel {n : Nat} : RelOp → BitVec n → BitVec n → Bool
  | .eq,   a, b => a == b
  | .ne,   a, b => a != b
  | .lt_s, a, b => a.slt b
  | .lt_u, a, b => a.ult b
  | .le_s, a, b => a.sle b
  | .le_u, a, b => a.ule b
  | .gt_s, a, b => b.slt a
  | .gt_u, a, b => b.ult a
  | .ge_s, a, b => b.sle a
  | .ge_u, a, b => b.ule a

end Prim

/-- The language's integer operations on `UInt32`/`UInt64`, and its float operations on the
    floats' bits with canonical NaNs (`Support/Dynamics/Floats.lean`). For the interpreter and
    kernel-checked runs only; no theorem about the relation, the Fundamental Property or adequacy
    uses it.  `[spec §8, §37]` -/
def wasmHost : Host where
  bin32 o a b := .ofBitVec (Prim.bin o a.toBitVec b.toBitVec)
  bin64 o a b := .ofBitVec (Prim.bin o a.toBitVec b.toBitVec)
  div32 o a b := (Prim.div o a.toBitVec b.toBitVec).map .ofBitVec
  div64 o a b := (Prim.div o a.toBitVec b.toBitVec).map .ofBitVec
  un32 o a := .ofBitVec (Prim.un o a.toBitVec)
  un64 o a := .ofBitVec (Prim.un o a.toBitVec)
  eqz32 a := a == 0
  eqz64 a := a == 0
  rel32 o a b := Prim.rel o a.toBitVec b.toBitVec
  rel64 o a b := Prim.rel o a.toBitVec b.toBitVec
  wrap a := .ofBitVec (a.toBitVec.truncate 32)
  extendS a := .ofBitVec (a.toBitVec.signExtend 64)
  extendU a := .ofBitVec (a.toBitVec.zeroExtend 64)
  extend32S a := .ofBitVec ((a.toBitVec.truncate 32).signExtend 64)
  wrap8 a := a.toUInt8
  extend8U a := a.toUInt32
  fbin := PrimF.fbin .canonical
  fun1 := PrimF.fun1 .canonical
  frel := PrimF.frel
  convert := PrimF.convert
  trunc := PrimF.trunc
  truncSat := PrimF.truncSat
  demote := PrimF.demote .canonical
  promote := PrimF.promote .canonical
  fixLimit := 2 ^ 64

/-- `wasmHost` with the NaN an arithmetic float operation answers resolved by `r`.
    `[spec §37]` -/
def wasmHostAt (r : PrimF.NaNs) : Host :=
  { wasmHost with
    fbin := PrimF.fbin r
    fun1 := PrimF.fun1 r
    demote := PrimF.demote r
    promote := PrimF.promote r }

/-- **`ℍ` implements the language's primitive operations** (SPEC §8, §37): it is `wasmHost` at
    every operation, except that a NaN which `add`, `sub`, `mul`, `div`, `min`, `max`, `sqrt`,
    `ceil`, `floor`, `trunc`, `nearest`, `demote` or `promote` answers may be any NaN.
    `copysign`, `abs` and `neg` act on the bits and keep a NaN's sign and payload.
    `[spec §37]` -/
structure Host.Conforms (ℍ : Host) : Prop where
  bin32 : ℍ.bin32 = wasmHost.bin32
  bin64 : ℍ.bin64 = wasmHost.bin64
  div32 : ℍ.div32 = wasmHost.div32
  div64 : ℍ.div64 = wasmHost.div64
  un32 : ℍ.un32 = wasmHost.un32
  un64 : ℍ.un64 = wasmHost.un64
  eqz32 : ℍ.eqz32 = wasmHost.eqz32
  eqz64 : ℍ.eqz64 = wasmHost.eqz64
  rel32 : ℍ.rel32 = wasmHost.rel32
  rel64 : ℍ.rel64 = wasmHost.rel64
  wrap : ℍ.wrap = wasmHost.wrap
  extendS : ℍ.extendS = wasmHost.extendS
  extendU : ℍ.extendU = wasmHost.extendU
  extend32S : ℍ.extend32S = wasmHost.extend32S
  wrap8 : ℍ.wrap8 = wasmHost.wrap8
  extend8U : ℍ.extend8U = wasmHost.extend8U
  fbin : ∀ f o a b, PrimF.NaNEq f (ℍ.fbin f o a b) (wasmHost.fbin f o a b)
  copysign : ∀ f a b, ℍ.fbin f .copysign a b = wasmHost.fbin f .copysign a b
  fun1 : ∀ f o a, PrimF.NaNEq f (ℍ.fun1 f o a) (wasmHost.fun1 f o a)
  abs : ∀ f a, ℍ.fun1 f .abs a = wasmHost.fun1 f .abs a
  neg : ∀ f a, ℍ.fun1 f .neg a = wasmHost.fun1 f .neg a
  frel : ℍ.frel = wasmHost.frel
  convert : ℍ.convert = wasmHost.convert
  trunc : ℍ.trunc = wasmHost.trunc
  truncSat : ℍ.truncSat = wasmHost.truncSat
  demote : ∀ a, PrimF.NaNEq .f32 (ℍ.demote a) (wasmHost.demote a)
  promote : ∀ a, PrimF.NaNEq .f64 (ℍ.promote a) (wasmHost.promote a)

/-- **Every resolution of the NaNs implements the operations**: `wasmHostAt r` conforms when
    `r`'s answers are NaNs. `wasmHost` (the canonical NaN) is the case `r = canonical`.
    `[spec §37]` -/
theorem wasmHostAt_conforms {r : PrimF.NaNs} (hr : r.Ok) : (wasmHostAt r).Conforms where
  bin32 := rfl
  bin64 := rfl
  div32 := rfl
  div64 := rfl
  un32 := rfl
  un64 := rfl
  eqz32 := rfl
  eqz64 := rfl
  rel32 := rfl
  rel64 := rfl
  wrap := rfl
  extendS := rfl
  extendU := rfl
  extend32S := rfl
  wrap8 := rfl
  extend8U := rfl
  fbin f o a b := PrimF.fbin_nanEq hr PrimF.NaNs.canonical_ok f o a b
  copysign f a b := PrimF.fbin_copysign r .canonical f a b
  fun1 f o a := PrimF.fun1_nanEq hr PrimF.NaNs.canonical_ok f o a
  abs f a := PrimF.fun1_abs r .canonical f a
  neg f a := PrimF.fun1_neg r .canonical f a
  frel := rfl
  convert := rfl
  trunc := rfl
  truncSat := rfl
  demote a := PrimF.demote_nanEq hr PrimF.NaNs.canonical_ok a
  promote a := PrimF.promote_nanEq hr PrimF.NaNs.canonical_ok a

theorem wasmHost_conforms : wasmHost.Conforms := wasmHostAt_conforms PrimF.NaNs.canonical_ok

/-! Spot checks of `wasmHost` against the reference results of Wasm's integer instructions, by
the kernel. -/

example : wasmHost.bin32 .add 0xFFFFFFFF 2 = 1 := by decide
example : wasmHost.bin32 .mul 0x10000 0x10000 = 0 := by decide
example : wasmHost.bin32 .sub 3 5 = 0xFFFFFFFE := by decide
example : wasmHost.bin32 .shl 1 33 = 2 := by decide
example : wasmHost.bin32 .shr_s 0x80000000 4 = 0xF8000000 := by decide
example : wasmHost.bin32 .shr_u 0x80000000 4 = 0x08000000 := by decide
example : wasmHost.bin32 .rotl 0x80000001 1 = 3 := by decide
example : wasmHost.bin32 .rotr 3 1 = 0x80000001 := by decide
example : wasmHost.div32 .div_s 0xFFFFFFF9 2 = some 0xFFFFFFFD := by decide
example : wasmHost.div32 .div_u 0xFFFFFFF9 2 = some 0x7FFFFFFC := by decide
example : wasmHost.div32 .rem_s 0xFFFFFFF9 2 = some 0xFFFFFFFF := by decide
example : wasmHost.div32 .rem_u 7 0 = none := by decide
example : wasmHost.div32 .div_s 0x80000000 0xFFFFFFFF = none := by decide
example : wasmHost.un32 .clz 1 = 31 := by decide
example : wasmHost.un32 .clz 0 = 32 := by decide
example : wasmHost.un32 .ctz 8 = 3 := by decide
example : wasmHost.un32 .popcnt 0xF0F0 = 8 := by decide
example : wasmHost.un32 .extend8_s 0x80 = 0xFFFFFF80 := by decide
example : wasmHost.rel32 .lt_s 0xFFFFFFFF 0 = true := by decide
example : wasmHost.rel32 .lt_u 0xFFFFFFFF 0 = false := by decide
example : wasmHost.wrap 0x100000005 = 5 := by decide
example : wasmHost.extendS 0xFFFFFFFF = 0xFFFFFFFFFFFFFFFF := by decide
example : wasmHost.extendU 0xFFFFFFFF = 0xFFFFFFFF := by decide
example : wasmHost.extend32S 0x80000000 = 0xFFFFFFFF80000000 := by decide
example : wasmHost.bin64 .mul 0x100000000 0x100000000 = 0 := by decide
example : wasmHost.wrap8 0x1234 = 0x34 := by decide
example : wasmHost.extend8U 0xFF = 255 := by decide
example : wasmHost.un64 .clz 1 = 63 := by decide

end BoCa
