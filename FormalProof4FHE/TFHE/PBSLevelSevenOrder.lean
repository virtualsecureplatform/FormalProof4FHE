module
public import FormalProof4FHE.TFHE.PBSLevelSevenRisk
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
set_option exponentiation.threshold 18000

section Bounds
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op)
local notation "G" => os.length
local notation "op" => ((0,0) : Op)

theorem improves : risk rows bits t os ≤ OrderBand.risk rows bits t os :=
  Hybrid.mean_le rows fun _ => Finset.expect_le_expect fun _ _ =>
    monoFlag (remains_orderBand _)

theorem linked (d : ℕ) {p q : ℕ} (Hq : Hybrid.Budget d p q)
    (hg : 5325 ≤ G) (hn : G ≤ 5517) (hl : Fiber.linked os) (hb : ∀ o ∈ os, o = op) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      risk rows bits t os + G * (1/2^p) + 231/2^40 := by
  have hu : (G : ℝ) ≤ 5517 := by exact_mod_cast hn
  linarith only [hu, TwoWeights.arbitrary tuned rows bits t os d Hq, account rows bits t os hn,
    tape rows bits t os hn hg hl hb, Distance.base72 rows bits t os hl (by omega)]

theorem probability (d : ℕ) {p q : ℕ} (Hq : Hybrid.Budget d p q)
    (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      risk rows bits t (chain g) + g * (1/2^p) + 231/2^40 := by
  have hh := linked rows bits t (chain g) d Hq (by simpa [chain]) (by simpa [chain])
    (Fiber.self_linked g) (fun _ ho => (List.mem_replicate.mp ho).2)
  rwa [show (chain g).length = g by simp [chain]] at hh

def fits (g d : ℕ) := 5328 ≤ g → risk rows bits t (chain g) ≤
  g * (if d ≤ 69 then 61/2^46 else 45/2^46)

theorem certified (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72)
    (g : ℕ) (hn : g ≤ 5517) (ha : fits rows bits t g d) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      g * (1/2^40) := by
  by_cases h : g ≤ 5327
  · have hh := Taper.per82 bits rows t (chain g) (Fiber.self_linked g) (by simpa [chain])
    rw [show (chain g).length = g by simp [chain]] at hh
    exact (measureReal_mono (Margin.shrink bits t hd (by omega : d ≤ 82) (chain g))).trans hh
  have hg : 5328 ≤ g := by omega
  have he : (5328 : ℝ) ≤ g := by exact_mod_cast hg
  have hh := ha hg
  by_cases hz : d ≤ 69
  · rw [ite_eq_left hz] at hh
    refine (measureReal_mono (Margin.shrink bits t hd hz (chain g))).trans
      ((probability rows bits t 69 Hybrid.budget69 g (by omega) hn).trans ?_)
    linarith only [he, hh]
  rw [ite_eq_right hz] at hh
  refine (measureReal_mono (Margin.shrink bits t hd hu (chain g))).trans
    ((probability rows bits t 72 Hybrid.budget72 g (by omega) hn).trans ?_)
  linarith only [he, hh]
end Bounds

section Orders
variable {n d : ℕ} (cs : Fin n → Cipher) (q : Tuple n)

theorem scarce (h : remains cs) (hd : 8 ≤ d) (hi : d ≤ 16)
    (hr : q ∈ finer cs) (hg : Quarter.grid d q)
    {g r : ℕ} (hn : n ≤ g) (hp : 0 < r) (ht : OrderBand.fitsCount g d (g - 5268) r) :
    (OrderBand.orders q d).card < r :=
  OrderBand.scarce cs q (remains_orderBand cs h) (by omega) hi (sub_finer cs hr) hg hn hp ht

theorem all (h : remains cs) (hd : 8 ≤ d) (hi : d ≤ 16)
    (hr : q ∈ finer cs) (hg : Quarter.grid d q) (hn : n ≤ OrderBand.limit d) :
    (OrderBand.orders q d).card < d :=
  OrderBand.all cs q (remains_orderBand cs h) (by omega) hi (sub_finer cs hr) hg hn

theorem eight (h : remains cs) (hr : q ∈ finer cs) (hg : Quarter.grid 8 q)
    (hn : n ≤ 5517) : (OrderBand.orders q 8).card < 7 :=
  OrderBand.eight cs q (remains_orderBand cs h) (sub_finer cs hr) hg hn
end Orders
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
