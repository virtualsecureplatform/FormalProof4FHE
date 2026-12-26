module
public import FormalProof4FHE.TFHE.PBSPostLowBatch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.PostLow
open Double Triple.Dormant Transcript Harmonic
open TwoWeights (tuned)
open scoped Classical
open Sparse (issued)

set_option exponentiation.threshold 20000

def stop {v : ℕ} (cs : Fin v → Cipher) : Prop :=
  PostRank.stop cs ∨ foundLow cs

def remains {v : ℕ} (cs : Fin v → Cipher) : Prop :=
  ¬ stop cs ∧ TwoWeights.heavy tuned cs

theorem remains_postRank {v : ℕ} (cs : Fin v → Cipher) (h : remains cs) :
    PostRank.remains cs :=
  ⟨fun hs => h.1 (.inl hs), h.2⟩

section Bounds
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n + 1) → Bool) (t : Twiddles) (os : List Op)
local notation "G" => os.length
local notation "op" => ((0, 0) : Op)
local notation "L" => os.reverse

def prepaid := Hybrid.mean rows fun a : Hybrid.Base n =>
  let C := issued t a.1 (Hybrid.input bits a) L
  𝔼 u, flag (lowStop (C u))

theorem tape (hn : G ≤ 2 ^ 40) (hg : 5325 ≤ G)
    (hl : Fiber.linked os) (hb : ∀ o ∈ os, o = op) :
    prepaid rows bits t os ≤ 230 / 2 ^ 40 + 1 / 2 ^ 45 + 15 / 2 ^ 56 := by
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

theorem charge {v : ℕ} (cs : Fin v → Cipher) (h : TwoWeights.heavy tuned cs) :
    (lowStop cs ∨ Sparse.small cs 72) ∨ remains cs := by
  by_cases hf : foundLow cs
  · exact .inl (.inl (.inr hf))
  rcases PostRank.charge cs h with (hp | hsm) | hr
  · exact .inl (.inl (.inl hp))
  · exact .inl (.inr hsm)
  · exact .inr ⟨fun hs => hs.elim hr.1 hf, hr.2⟩

theorem account :
    TwoWeights.risk tuned rows bits t os ≤
      prepaid rows bits t os + Sparse.risk rows bits t os 72 + risk rows bits t os := by
  unfold TwoWeights.risk prepaid Sparse.risk risk
  rw [← Hybrid.mean_add, ← Hybrid.mean_add]
  refine Hybrid.mean_le rows fun _ => ?_
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ => (flag_union (charge _)).trans
    (add_le_add (flag_union id) le_rfl)

theorem improves : risk rows bits t os ≤ PostRank.risk rows bits t os :=
  Hybrid.mean_le rows fun _ => Finset.expect_le_expect fun _ _ =>
    monoFlag (remains_postRank _)

theorem linked (d : ℕ) {p q : ℕ} (Hq : Hybrid.Budget d p q)
    (hg : 5325 ≤ G) (hn : G ≤ 2 ^ 40) (hl : Fiber.linked os) (hb : ∀ o ∈ os, o = op) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      risk rows bits t os + G * (1 / 2 ^ p) + 231 / 2 ^ 40 := by
  have hd72 := (Distance.base72 rows bits t os hl hn).trans (PostRank.distance_small os hn)
  linarith only [TwoWeights.arbitrary tuned rows bits t os d Hq,
    account rows bits t os, tape rows bits t os hn hg hl hb, hd72]

theorem probability (d : ℕ) {p q : ℕ} (Hq : Hybrid.Budget d p q)
    (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 2 ^ 40) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      risk rows bits t (chain g) + g * (1 / 2 ^ p) + 231 / 2 ^ 40 := by
  have hh := linked rows bits t (chain g) d Hq (by simpa [chain]) (by simpa [chain])
    (Fiber.self_linked g) (fun _ ho => (List.mem_replicate.mp ho).2)
  rwa [show (chain g).length = g by simp [chain]] at hh

def fits (g d : ℕ) := 5328 ≤ g → risk rows bits t (chain g) ≤
  g * (if d ≤ 69 then 61 / 2 ^ 46 else 45 / 2 ^ 46)

theorem certified (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72)
    (g : ℕ) (hn : g ≤ 2 ^ 40) (ha : fits rows bits t g d) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      g * (1 / 2 ^ 40) := by
  by_cases h : g ≤ 5327
  · have hh := Taper.per82 bits rows t (chain g) (Fiber.self_linked g) (by simpa [chain])
    rw [show (chain g).length = g by simp [chain]] at hh
    exact (measureReal_mono (Margin.shrink bits t hd (by omega : d ≤ 82) (chain g))).trans hh
  have hg : 5328 ≤ g := by omega
  have he : (5328 : ℝ) ≤ g := by exact_mod_cast hg
  have hh := ha hg
  by_cases hz : d ≤ 69
  · simp only [hz, ↓reduceIte] at hh
    refine (measureReal_mono (Margin.shrink bits t hd hz (chain g))).trans
      ((probability rows bits t 69 Hybrid.budget69 g (by omega) hn).trans ?_)
    linarith only [he, hh]
  simp only [hz, ↓reduceIte] at hh
  refine (measureReal_mono (Margin.shrink bits t hd hu (chain g))).trans
    ((probability rows bits t 72 Hybrid.budget72 g (by omega) hn).trans ?_)
  linarith only [he, hh]
end Bounds

section Grids
variable {n : ℕ} (cs : Fin n → Cipher) (q : Tuple n)

theorem unpaid_not_grid1 (hn : n ≤ 5975) (h : remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs) : ¬ Quarter.grid 1 q :=
  grid1_empty cs q hn (remains_postRank cs h) hq

theorem unpaid_not_grid2_of_not_grid1 (hn : n ≤ 6780) (h : remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs) (hnot1 : ¬ Quarter.grid 1 q) :
    ¬ Quarter.grid 2 q := fun hg2 =>
  h.1 (.inr (.inl (elim_d2 cs q hn (remains_postRank cs h) hq hg2 hnot1)))

theorem unpaid_not_grid3_of_not_grid1 (hn : n ≤ 6422) (h : remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs) (hnot1 : ¬ Quarter.grid 1 q) :
    ¬ Quarter.grid 3 q := fun hg3 => by
  have hnot2 := unpaid_not_grid2_of_not_grid1 cs q (by omega) h hq hnot1
  exact h.1 (.inr (.inr (.inl (elim_d3 cs q hn (remains_postRank cs h) hq hg3 hnot2))))

theorem unpaid_not_grid4_of_not_grid1 (hn : n ≤ 6100) (h : remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs) (hnot1 : ¬ Quarter.grid 1 q) :
    ¬ Quarter.grid 4 q := fun hg4 => by
  have hnot3 := unpaid_not_grid3_of_not_grid1 cs q (by omega) h hq hnot1
  rcases elim_d4 cs q hn (remains_postRank cs h) hq hg4 hnot3 with hf4 | hm4
  · exact h.1 (.inr (.inr (.inr (.inl hf4))))
  · exact h.1 (.inr (.inr (.inr (.inr (.inr (.inl hm4))))))

theorem unpaid_not_grid4 (hn : n ≤ 5975) (h : remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs) : ¬ Quarter.grid 4 q :=
  unpaid_not_grid4_of_not_grid1 cs q (by omega) h hq (unpaid_not_grid1 cs q hn h hq)

theorem unpaid_not_grid5 (hn : n ≤ 5837) (h : remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs) : ¬ Quarter.grid 5 q := fun hg5 => by
  have hnot4 := unpaid_not_grid4 cs q (by omega) h hq
  rcases elim_d5 cs q hn (remains_postRank cs h) hq hg5 hnot4 with hf5 | hm5B | hm5C
  · exact h.1 (.inr (.inr (.inr (.inr (.inl hf5)))))
  · exact h.1 (.inr (.inr (.inr (.inr (.inr (.inr (.inl hm5B)))))))
  · exact h.1 (.inr (.inr (.inr (.inr (.inr (.inr (.inr hm5C)))))))

theorem strictly_finer4 (hn : n ≤ 5975) (h : remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs) :
    (∃ j, ¬ 4096 ∣ (q j).val) ∧ q ∈ Harmonic.residual (requests cs) :=
  ⟨not_forall.mp (unpaid_not_grid4 cs q hn h hq),
    TwoWeights.subset tuned cs (Finset.mem_inter.mp hq).1⟩

theorem strictly_finer5 (hn : n ≤ 5837) (h : remains cs)
    (hq : q ∈ TwoWeights.unpaid tuned cs) :
    (∃ j, ¬ 2048 ∣ (q j).val) ∧ q ∈ Harmonic.residual (requests cs) :=
  ⟨not_forall.mp (unpaid_not_grid5 cs q hn h hq),
    TwoWeights.subset tuned cs (Finset.mem_inter.mp hq).1⟩

theorem all10 {d : ℕ} (h : remains cs) (hd : 7 ≤ d) (hi : d ≤ 16)
    (hq : q ∈ TwoWeights.unpaid tuned cs) (hg : Quarter.grid d q)
    (hn : n ≤ QuarterMix.limit10 d) :
    (OrderBand.orders q d).card < d :=
  PostRank.all10 cs q (remains_postRank cs h) hd hi hq hg hn

theorem all19 {d : ℕ} (h : remains cs) (hd : 7 ≤ d) (hi : d ≤ 16)
    (hq : q ∈ TwoWeights.unpaid tuned cs) (hg : Quarter.grid d q)
    (hn : n ≤ QuarterMix.limit19 d) :
    (QuarterMix.orders19 q d).card < d :=
  PostRank.all19 cs q (remains_postRank cs h) hd hi hq hg hn

end Grids
end Circuit.PostLow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
