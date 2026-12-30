module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifRoots

@[expose] public section
/-! The serial WHIR loop runs the cached negacyclic transform on
the difference half. Its odd points already include the DIF twiddle.
The word-level scalar transform reads an arbitrary representative of
every Goldilocks input. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeGoldSolinas (Word value raw)


def reprWord (x : F) : Word := ⟨x.val,ZMod.val_lt x⟩

theorem value_repr (x : F) : value (reprWord x) = x := ZMod.natCast_zmod_val x

def limbs (d : ℕ) (v : Row) : List GoldWord :=
  List.ofFn fun i : Fin (2^d) => raw (reprWord (v i))

def words (d : ℕ) (w : F) (xs : List GoldWord) : Row := fun i =>
  ((NativeGoldNtt.forwardData d (reprWord w) xs).map goldValue)[i]?.getD 0

def native (d : ℕ) (w : F) (v : Row) : Row := words d w (limbs d v)

theorem reverse_eq (h : d ≤ 64) (i : Fin (2^d)) :
    (NTTButterfly.reverseIndex d i).val = word d i.val := by
  rw [ConcreteNTTBitReverse.word_eq_narrow d i.val h]
  exact (NativeGoldTwiddleIndex.reverse_index d i).symm

theorem words_eq (lo : 4 ≤ d) (hi : d ≤ 19) (xs : List GoldWord)
    (size : xs.length = 2^d) (v : Row)
    (rep : ∀ i < 2^d, goldValue (xs[i]?.getD 0) = v i)
    (i : ℕ) (lt : i < 2^d) :
    words d (generator (d+1)) xs i =
      evaluation d v (generator (d+1) ^ (2*word d i+1)) := by
  have prim := primitive lo hi
  have run := NativeGoldNttMeaning.forwardData_evaluation d
    (reprWord (generator (d+1))) xs size (by rw [value_repr]; exact prim)
  rw [words,run,List.getElem?_ofFn,dite_eq_left lt,Option.getD_some,value_repr]
  change (∑ j : Fin (2^d), goldValue (xs[j.val]?.getD 0) *
    NTTButterfly.nodes d (generator (d+1)) ⟨i,lt⟩ ^ j.val) = _
  rw [evaluation,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [rep _ j.isLt,NTTButterfly.nodes,reverse_eq (by omega),mul_comm]

theorem native_eq (lo : 4 ≤ d) (hi : d ≤ 19) (v : Row) (i : ℕ) (lt : i < 2^d) :
    native d (generator (d+1)) v i =
      evaluation d v (generator (d+1) ^ (2*word d i+1)) := by
  refine words_eq lo hi (limbs d v) (List.length_ofFn) v ?_ _ lt
  intro j hj
  rw [limbs,List.getElem?_ofFn,dite_eq_left hj,Option.getD_some]
  exact value_repr _

def delta (d : ℕ) (v : Row) (i : ℕ) := v i - v (2^d+i)

theorem difference (lo : 5 ≤ d) (hi : d ≤ 19) (v : Row) (i : ℕ) (lt : i < 2^d) :
    native d (generator (d+1)) (delta d v) i =
      dif d (generator d) (highPart d (generator (d+1)) v) i := by
  have ord : 0 < d → generator d ^ (2^(d-1) : ℕ) = -1 := by
    intro h
    have p := primitive (d := d-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel h] at p
    apply NTTButterfly.half_power
    rwa [Nat.sub_add_cancel h]
  rw [native_eq (by omega) hi _ _ lt,HayateKeyTransform.transform _ _ _ _ (by omega) lt ord,
    ← square lo hi,pow_succ _ (2*word d i),pow_mul _ 2 (word d i),evaluation,evaluation]
  apply Finset.sum_congr rfl
  intro j _
  rw [delta,highPart,mul_pow]
  ring

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
