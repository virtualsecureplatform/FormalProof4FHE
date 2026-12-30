module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeForward
public import FormalProof4FHE.HasteBoots.NativeGoldNttInverse

@[expose] public section
/-! Relate the forward table stored in a constructed Goldilocks
plan to the word list consumed by the extracted transform. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

open ConcreteNTTGoldTable (newTable plan_certified)
open NativeGoldSolinas (value raw canonical)
open NativeGoldNtt (twiddles reverse reverse_bound)
open NativeGoldNttTwiddles (twiddles_value reverse_involution)
open NativeGoldNttInverse (word_reverse width_bound)

open ConcreteNTTTwiddleArray (powerWord powerWord_cast powerWord_canonical)
open WhirVirtualNTT (rootWord)

variable {d : ℕ} {t : ConcreteNTTGoldTable.Table} (built : newTable d = .created t)

/-- The equality is on the stored 64-bit words, including canonicality. -/
theorem forward_table :
    t.plan.twiddle.toList = (twiddles d (rootWord t built)).map raw := by
  have cert := plan_certified d t built
  have hm : t.plan.divisor.divisor.val = goldilocksModulus := by
    rw [cert.retainedDivisor,cert.modulus]; rfl
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2^d
  · let j := reverse d i
    have read := (cert.twiddleValues j (reverse_bound _ _)).1
    have addr : ConcreteNTTTwiddleIndices.forward d j = i := by
      rw [ConcreteNTTTwiddleIndices.forward,word_reverse _ _ (width_bound built)]
      exact reverse_involution d i hi
    rw [addr] at read
    have lo := powerWord_canonical _ cert.initialized t.plan.root j
    rw [hm] at lo
    have eq := powerWord_cast _ cert.initialized t.plan.root j
    rw [hm] at eq
    have val := twiddles_value d (rootWord t built) ⟨i,hi⟩
    have hr : value (rootWord t built) = (t.plan.root.val : NativeFields.Goldilocks) :=
      congrArg (fun k : ConcreteNTTLimbArithmetic.Limb => (k.val : NativeFields.Goldilocks))
        (ConcreteNTTGoldTable.origin _ _ built).2
    rw [hr,value] at val
    have fit : i < (twiddles d (rootWord t built)).length := by
      rw [NativeGoldNtt.twiddles_length]; exact hi
    rw [Array.getElem?_toList,read,List.getElem?_map,List.getElem?_eq_getElem fit,Option.map_some]
    refine congrArg some (Fin.ext ?_)
    have same := congrArg ZMod.val (eq.trans val.symm)
    rw [ZMod.val_natCast_of_lt lo,ZMod.val_natCast_of_lt (Fin.isLt _)] at same
    exact same
  rw [List.getElem?_eq_none (by rw [Array.length_toList,cert.forwardLength]; omega),
    List.getElem?_eq_none (by rw [List.length_map,NativeGoldNtt.twiddles_length]; omega)]

def stored (t : ConcreteNTTGoldTable.Table) := t.plan.twiddle.toList.map canonical

theorem stored_eq : stored t = twiddles d (rootWord t built) := by
  have e : canonical ∘ raw = id := by
    funext a
    apply Fin.ext
    exact ite_eq_right (not_le.mpr a.isLt)
  rw [stored,forward_table built,List.map_map,e,List.map_id]

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
