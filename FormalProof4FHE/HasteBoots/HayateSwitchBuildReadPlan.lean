module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildReadArray

@[expose] public section
/-! Recover all fourteen fields in declaration order. Read the
retained root through the extracted Plan::root accessor. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Build
open NativeFields (goldilocksModulus)
open ConcreteNTTLimbArithmetic (radix Limb)
open ConcreteNTTU256Mul64 (Word multiply)
open ConcreteNTTU256Mul128 (Wide)
open ConcreteNTTDiv64Initialization (State)
open Source.Code (Entry Path Total)

open ConcreteNTTGoldPlan (Plan)

def plan (p : Plan) : V :=
  fields [limb p.root,array p.rootPowers,array p.rootPowersShoup,
    array p.twiddle,array p.twiddleShoup,array p.inverseTwiddle,
    array p.inverseTwiddleShoup,limb p.modulus,divisor p.divisor,
    limb p.pBarrett,limb p.bigQ,limb p.nInverse,
    limb p.nInverseShoup,indices p.reverseLsbs]

def packPlan (v : V) : V :=
  fields [v.field 0,v.field 1,v.field 2,v.field 3,v.field 4,v.field 5,
    v.field 6,v.field 7,v.field 8,v.field 9,v.field 10,v.field 11,
    v.field 12,v.field 13]

def observed : V → V
  | .data 0 _ => .absent
  | .data 1 f => .present (packPlan (f 0))
  | _ => .empty

def root (p : Plan) := Code.evaluate literals Code.rootRead 1 [plan p]

theorem root_eq (p : Plan) : root p = some (limb p.root) := rfl

namespace Read

def planOf (v : V) : Option Plan := do
  pure ⟨← word (v.field 0),← all word (v.field 1),← all word (v.field 2),
    ← all word (v.field 3),← all word (v.field 4),← all word (v.field 5),
    ← all word (v.field 6),← word (v.field 7),← divider (v.field 8),
    ← word (v.field 9),← word (v.field 10),← word (v.field 11),
    ← word (v.field 12),← all nat (v.field 13)⟩

def decode : V → Option (Option Plan)
  | .data 0 _ => some none
  | .data 1 f => (planOf (f 0)).map some
  | _ => none

theorem planOf_eq (p : Plan) : planOf (plan p) = some p := by
  change (do
    pure (Plan.mk
      (← word (limb p.root)) (← all word (array p.rootPowers))
      (← all word (array p.rootPowersShoup)) (← all word (array p.twiddle))
      (← all word (array p.twiddleShoup)) (← all word (array p.inverseTwiddle))
      (← all word (array p.inverseTwiddleShoup)) (← word (limb p.modulus))
      (← divider (divisor p.divisor)) (← word (limb p.pBarrett))
      (← word (limb p.bigQ)) (← word (limb p.nInverse))
      (← word (limb p.nInverseShoup)) (← all nat (indices p.reverseLsbs)))) = _
  simp only [word_eq,array_eq,divider_eq,indices_eq,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem decode_eq (p : Plan) : decode (.present (plan p)) = some (some p) := by
  change (planOf (plan p)).map some = _
  rw [planOf_eq,Option.map_some]

end Read

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
