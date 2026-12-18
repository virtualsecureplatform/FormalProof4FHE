module
public import FormalProof4FHE.HasteBoots.WhirPooledPotential
public import FormalProof4FHE.HasteBoots.WhirPooledVolume
public import FormalProof4FHE.HasteBoots.WhirPooledExpected

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledSeed

open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestWorkSeed (failure targets known cover cap fixed)
open WhirHonestWorkSurvival (Known charge)
open WhirSharedMachine (history)
open OracleProgramMachine (step)
open WhirPooledTrial (active)
open WhirPooledVolume (volume visible)
open WhirPooledPotential (credit)
open WhirMerkleCache (hit)
open WhirHonestAdaptivePlan (cost)
noncomputable section

variable {A : Type} (p : OracleProgram.Program A)

def live (i : ℕ) := (failure step p i)ᶜ ∩ active step p i

theorem past (i : ℕ) : Known step p i (live p i) := by
  intro u v eq
  simp only [live,Set.mem_inter_iff,known step p i u v eq,active,Set.mem_ofPred_eq,
    (WhirMerkleCache.stable step p le_rfl u v eq).1]

theorem prior (i : ℕ) : live p (i+1) ⊆ live p i := by
  rintro u ⟨ok,h⟩
  constructor
  · intro bad
    obtain ⟨j,m⟩ := Set.mem_iUnion.mp bad
    exact ok (Set.mem_iUnion.mpr ⟨j.castSucc,m⟩)
  · have lt := WhirPooledExpected.live p u _ h
    have hi : i < cost p u := by omega
    change CausalSeedExposure.request step (history step i p u).1 ≠ none
    unfold history
    rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).2.1,
      List.getElem?_eq_getElem hi]
    simp

def newHit (i : ℕ) := live p i ∩ hit step p i (targets step p i)

theorem growth (i : ℕ) :
    law (failure step p (i+1)) ≤ law (failure step p i) + law (newHit p i) := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro u bad
  by_cases done : u ∈ failure step p i
  · exact .inl done
  obtain ⟨j,h⟩ := Set.mem_iUnion.mp bad
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with lt|eq
  · exact .inl (Set.mem_iUnion.mpr ⟨⟨j,lt⟩,h⟩)
  · have a : u ∈ hit step p i (targets step p i) := by rw [← eq]; exact h
    refine .inr ⟨⟨done,?_⟩,a⟩
    obtain ⟨x,_,f,_⟩ := a
    intro no
    change CausalSeedExposure.request step (history step i p u).1 = none at no
    unfold WhirSharedMachine.first at f
    rw [no] at f
    contradiction

theorem separate (i : ℕ) :
    law (newHit p i) + law (live p (i+1)) ≤ law (live p i) := by
  have dis : Disjoint (newHit p i) (live p (i+1)) := by
    rw [Set.disjoint_left]
    intro u h m
    exact m.1 (Set.mem_iUnion.mpr ⟨Fin.last i,h.2⟩)
  rw [← measure_union dis (WhirHonestWorkSurvival.measurable _ _ _ _ (past p _))]
  exact measure_mono (Set.union_subset Set.inter_subset_left (prior p i))

set_option exponentiation.threshold 512 in
theorem hazard (i : ℕ) :
    law (newHit p i) ≤ law (live p i) * (((2*i+1 : ℕ) : ENNReal) / 2^256) := by
  refine (charge step p i _ _ (past p i) _ (cap step p i) (fixed step p le_rfl)).trans ?_
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply le_of_eq
  rw [Nat.cast_mul,Nat.cast_pow,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
    (by positivity) (by finiteness)]
  ring

def rate : ENNReal := 847 / 1000 / 2^128
def reserve (i : ℕ) := law (live p i) * ENNReal.ofReal (credit i)

theorem payment (i : ℕ) (hi : i+1 ≤ 2^128 + 2^48) :
    law (newHit p i) + reserve p (i+1) ≤ reserve p i + law (active step p i) * rate := by
  have lo := Nat.le_of_succ_le hi
  have next := WhirPooledPotential.range _ hi
  have q := WhirPooledPotential.step i lo
  have s := ENNReal.toReal_mono (by finiteness) (separate p i)
  have b := ENNReal.toReal_mono (by finiteness) (hazard p i)
  have m := ENNReal.toReal_mono (by finiteness)
    (measure_mono (show live p i ⊆ active step p i from Set.inter_subset_right) (μ := law))
  unfold reserve rate
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_mul,
    ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal next.1,ENNReal.toReal_ofReal (WhirPooledPotential.range _ lo).1] at s b ⊢
  push_cast at b
  linarith only [mul_le_mul_of_nonneg_left s next.1,
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr next.2),
    mul_le_mul_of_nonneg_left q (ENNReal.toReal_nonneg (a := law (live p i))),m]

theorem paid (q : ℕ) (hi : q ≤ 2^128 + 2^48) :
    law (failure step p q) + reserve p q ≤ volume step p q * rate := by
  induction q with
  | zero => simp [WhirHonestWorkSeed.failure,reserve,credit,WhirPooledPotential.poly]
  | succ i ih =>
    have eq : volume step p (i+1) = volume step p i + law (active step p i) := by
      unfold WhirPooledVolume.volume
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [eq,add_mul]
    refine (add_le_add (growth p i) le_rfl).trans ?_
    rw [add_assoc]
    refine (add_le_add le_rfl (payment p i hi)).trans ?_
    rw [← add_assoc]
    exact add_le_add (ih (Nat.le_of_succ_le hi)) le_rfl

theorem bound (q : ℕ) (hi : q ≤ 2^128 + 2^48) :
    law (WhirSeedPrefix.bad step p q 32) ≤ volume step p q * rate :=
  (measure_mono (cover step p q)).trans (le_self_add.trans (paid p q hi))

end
end FormalProof4FHE.HasteBoots.WhirPooledSeed
