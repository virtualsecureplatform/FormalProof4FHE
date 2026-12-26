module
public import FormalProof4FHE.TFHE.PBSLevelSevenBatch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic
open TwoWeights (tuned)
open scoped Classical
open Sparse (issued)
set_option exponentiation.threshold 18000

def remains {n : ℕ} (cs : Fin n → Cipher) :=
  ¬ stop cs ∧ ¬ ParityWalk.lost cs ∧ heavy cs

theorem sub_finer {n : ℕ} (cs : Fin n → Cipher) : finer cs ⊆ LevelSix.finer cs := by
  intro q hq
  obtain ⟨hu, hg7⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨hu, fun hg6 => hg7 fun j => ?_⟩
  exact Nat.dvd_trans (by decide : 2^(16-7) ∣ 2^(16-6)) (hg6 j)

theorem remains_orderBand {n : ℕ} (cs : Fin n → Cipher) (h : remains cs) :
    OrderBand.remains cs :=
  ⟨fun ho => h.1 (.inl ho), h.2.1,
    lt_of_lt_of_le h.2.2 (Finset.sum_le_sum_of_subset_of_nonneg (sub_finer cs)
      (fun q _ _ => inv_nonneg.mpr (Quarter.scale_pos q).le))⟩

theorem finer_eq_filter {n : ℕ} (cs : Fin n → Cipher) :
    finer cs = (LevelSix.finer cs).filter (fun b => ¬ Quarter.grid 7 b) := by
  ext q
  simp only [finer, LevelSix.finer, Finset.mem_filter]
  refine ⟨fun ⟨hu, hg7⟩ => ⟨⟨hu, fun hg6 => hg7 fun j =>
    Nat.dvd_trans (by decide : 2^(16-7) ∣ 2^(16-6)) (hg6 j)⟩, hg7⟩,
    fun ⟨⟨hu, _⟩, hg7⟩ => ⟨hu, hg7⟩⟩

theorem covered {v : ℕ} (cs : Fin v → Cipher) (hn : v ≤ 5517) (h : OrderBand.remains cs) :
    found cs ∨ remains cs := by
  by_cases hf : found cs
  · exact .inl hf
  right
  refine ⟨fun hs => ?_, h.2.1, ?_⟩
  · rcases hs with ho | ho
    · exact h.1 ho
    · exact hf ho
  have heq : finer cs = LevelSix.finer cs := by
    rw [finer_eq_filter]
    apply Finset.filter_true_of_mem
    exact fun q hq hg7 => hf (split7 cs q hn h hq hg7)
  unfold heavy
  rw [heq]
  exact h.2.2

theorem strictly_finer {v : ℕ} (cs : Fin v → Cipher) (q : Tuple v) (hq : q ∈ finer cs) :
    (∃ j, ¬ 512 ∣ (q j).val) ∧ q ∈ Harmonic.residual (requests cs) := by
  obtain ⟨hr, hh⟩ := Finset.mem_filter.mp hq
  exact ⟨not_forall.mp hh, (RelationBands.remaining cs q (TwoWeights.inside tuned cs q hr).1).1⟩

theorem unpaid_not_grid7 {v : ℕ} (cs : Fin v → Cipher) (q : Tuple v)
    (hn : v ≤ 5517) (h : remains cs) (hq : q ∈ TwoWeights.unpaid tuned cs) :
    ¬ Quarter.grid 7 q := by
  intro hg7
  have hob := remains_orderBand cs h
  by_cases hg6 : Quarter.grid 6 q
  · rcases LevelSix.split q cs hn h.2.1 hq hg6 with ha | hl
    · exact h.1 (.inl (.inl (.inl (.inr ha))))
    · exact h.1 (.inl (.inl (.inr hl)))
  · have h6f : q ∈ LevelSix.finer cs := Finset.mem_filter.mpr ⟨hq, hg6⟩
    exact h.1 (.inr (split7 cs q hn hob h6f hg7))

variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op)
local notation "G" => os.length
local notation "op" => ((0,0) : Op)
local notation "L" => os.reverse

def prepaid := Hybrid.mean rows fun a : Hybrid.Base n =>
  let C := issued t a.1 (Hybrid.input bits a) L
  𝔼 u, flag (stop (C u))

theorem tape (hn : G ≤ 5517) (hg : 5325 ≤ G)
    (hl : Fiber.linked os) (hb : ∀ o ∈ os, o = op) :
    prepaid rows bits t os ≤ 230/2^40 + 1/2^45 + 1/2^534 + 1/2^73 + 10/2^56 + 1/2^82 := by
  have hh := Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    both a.1 t (Hybrid.input bits a) L (by simpa) (by simpa) (by simpa)
      (fun o h => hb o (List.mem_reverse.mp h)))
  rw [Hybrid.mean_add, Logged.normalized] at hh
  have he := Sparse.fixed (n := n) rows
    (fun s R r => flag (¬ Greedy.cool (secret s) t r R)) (fun s r => Greedy.bad (secret s) t r)
  exact hh.trans ((add_le_add he le_rfl).trans (by norm_num))

def risk := Hybrid.mean rows fun a : Hybrid.Base n =>
  let C := issued t a.1 (Hybrid.input bits a) L
  𝔼 u, flag (remains (C u))

theorem charge {v : ℕ} (cs : Fin v → Cipher) (hn : v ≤ 5517) (h : TwoWeights.heavy tuned cs) :
    (stop cs ∨ Sparse.small cs 72) ∨ remains cs := by
  rcases OrderBand.charge cs hn h with (ho | hs) | hr
  · exact .inl (.inl (.inl ho))
  · exact .inl (.inr hs)
  rcases covered cs hn hr with hf | hrem
  · exact .inl (.inl (.inr hf))
  · exact .inr hrem

theorem account (hn : G ≤ 5517) :
    TwoWeights.risk tuned rows bits t os ≤
      prepaid rows bits t os + Sparse.risk rows bits t os 72 + risk rows bits t os := by
  unfold TwoWeights.risk prepaid Sparse.risk risk
  rw [←Hybrid.mean_add, ←Hybrid.mean_add]
  refine Hybrid.mean_le rows fun _ => ?_
  rw [←Finset.expect_add_distrib, ←Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ => (flag_union (charge _ (by simpa))).trans
    (add_le_add (flag_union id) le_rfl)
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
