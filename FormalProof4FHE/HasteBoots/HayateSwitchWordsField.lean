module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsOps
public import FormalProof4FHE.HasteBoots.HayateSwitchGoldWire

@[expose] public section
/-! Release callers can keep the quotient by Goldilocks equality in their
local cells. Check each operation on arbitrary raw representatives before
choosing a section of the quotient for the interpreter. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024


open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words


def Op.field : Op → Goldilocks → Goldilocks → Goldilocks
  | .plus => (· + ·)
  | .minus => (· - ·)
  | .times => (· * ·)

theorem Op.field_eq (o : Op) (x y : GoldWord) :
    goldValue (o.spec x y) = o.field (goldValue x) (goldValue y) := by
  cases o
  · exact add_value x y
  · exact sub_value x y
  · exact mul_value x y

theorem binary_field (o : Op) (x y : GoldWord) :
    goldValue (source.binary o x y) = o.field (goldValue x) (goldValue y) := by
  rw [source_eq]
  exact o.field_eq x y

theorem write_field (o : Op) (x y : GoldWord) :
    goldValue (source.write o x y) = o.field (goldValue x) (goldValue y) := by
  rw [source_eq]
  exact o.field_eq x y

theorem value_field (x : GoldWord) : source.value x = (goldValue x).val := by
  rw [source_eq,goldValue_val]
  rfl

theorem equal_field (x y : GoldWord) :
    source.equal x y = decide (goldValue x = goldValue y) := by
  rw [source_eq]
  rfl

structure FieldOps where
  zero : Goldilocks
  one : Goldilocks
  value : Goldilocks → ℕ
  equal : Goldilocks → Goldilocks → Bool
  binary : Op → Goldilocks → Goldilocks → Goldilocks
  write : Op → Goldilocks → Goldilocks → Goldilocks

def lift (r : Goldilocks → GoldWord) : FieldOps :=
  ⟨goldValue source.zero,goldValue source.one,fun x => source.value (r x),
   fun x y => source.equal (r x) (r y),
   fun o x y => goldValue (source.binary o (r x) (r y)),
   fun o x y => goldValue (source.write o (r x) (r y))⟩

def fieldModel : FieldOps :=
  ⟨0,1,ZMod.val,fun x y => decide (x = y),Op.field,Op.field⟩

theorem lift_eq (r : Goldilocks → GoldWord) (h : ∀ x, goldValue (r x) = x) :
    lift r = fieldModel := by
  rw [lift,fieldModel,FieldOps.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [source_eq]
    exact Nat.cast_zero
  · rw [source_eq]
    exact Nat.cast_one
  · funext x
    rw [value_field,h]
  · funext x y
    rw [equal_field,h,h]
  · funext o x y
    rw [binary_field,h,h]
  · funext o x y
    rw [write_field,h,h]

def fieldSource := lift Wire.gold

theorem fieldSource_eq : fieldSource = fieldModel :=
  lift_eq Wire.gold Wire.gold_eq

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
