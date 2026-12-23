import FormalProof4FHE.LWE.GSWOneCircularBlockGame

/-! # A binary LWE obstruction for interval search -/

open OracleComp
open scoped FormalProof4FHE ENNReal Topology

namespace FormalProof4FHE.LWE.GSWOneCircular.Carry.Interval.Block
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def dim (k : ℕ) := (dimension k - 2) / 8

def partition (k : ℕ) : Partition (first k) (second k) (dim k) where
  pos := {
    toFun := fun x ↦ ⟨(finProdFinEquiv x).val + 2, by
      have h := (finProdFinEquiv x).isLt
      change (finProdFinEquiv x).val < 8 * ((dimension k - 2) / 8) at h
      omega⟩
    inj' := by
      intro x y h
      apply finProdFinEquiv.injective
      apply Fin.ext
      exact Nat.add_right_cancel (congrArg Fin.val h) }
  left := by intro x h; have := congrArg Fin.val h; simp [first] at this
  right := by intro x h; have := congrArg Fin.val h; simp [second] at this

def noise (k : ℕ) : ProbComp (ZMod (modulus k)) :=
  (GaussianIntegerWeights.modularTable (modulus k) (scale k)
    (narrowPrecision k)).bitSampler (narrowPrecision k)

theorem bounded (k : ℕ) (e : ZMod (modulus k)) (he : e ∈ support (noise k)) :
    mag e ≤ scale k ^ 2 := by
  have h := WeightedSampler.Table.probEvent_bitSampler_eq_one_of_entries
    (GaussianIntegerWeights.modularTable (modulus k) (scale k)
      (narrowPrecision k)) (narrowPrecision k)
    (fun z ↦ mag z ≤ scale k ^ 2)
    (fun entry hentry ↦ GaussianIntegerWeights.modularTable_entries_bounded _ _ _ entry hentry)
  exact (probEvent_eq_one_iff.mp h).2 e he

variable {rows : ℕ → ℕ} (search : ∀ k, Search (modulus k) (dimension k) (rows k))

noncomputable def blockCost (b : Fin 8) (k : ℕ) :=
  cost ((partition k).atBlock b) (search k) (narrow k) (scale k ^ 2) (noise k)

theorem gap (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ (∑ b, blockCost search b k) + (∑ b, blockCost search b k) + rejection search k := by
  have hb : 4 * scale k ^ 2 ≤ narrowPrecision k := by
    have ht : 2 ≤ scale k := by unfold scale; omega
    unfold narrowPrecision
    rw [show 4 = 2 + 2 by rfl, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2)
  have hs := success_le (search k) (narrow k) _ (noise k) (first k) (second k)
    (narrowPrecision k) (partition k) hb (bounded k)
  have hc := probEvent_compl (training (narrow k) (dimension k) (rows k))
    (fun X ↦ Pass X (search k X) (first k) (second k) (narrowPrecision k))
  rw [probFailure_eq_zero, tsub_zero] at hc
  rw [← hc]
  refine add_le_add hs ?_
  rw [training, probEvent_map]
  exact le_rfl

theorem interval_obstruction (hard : ∀ b, negligible (blockCost search b)) :
    ¬negligible (rejection search) := by
  intro hp
  have hs := negligible_sum (s := Finset.univ) (f := blockCost search) (fun b _ ↦ hard b)
  have h := negligible_add (negligible_add hs hs) hp
  let total := fun k ↦ ∑ b, blockCost search b k
  have ht : Filter.Tendsto (total + total + rejection search) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using h 0
  obtain ⟨k, hk, hk'⟩ := ((ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).and
    (Filter.eventually_ge_atTop 1)).exists
  apply hk.not_ge
  simpa only [total, Pi.add_apply] using gap search k hk'

end FormalProof4FHE.LWE.GSWOneCircular.Carry.Interval.Block
