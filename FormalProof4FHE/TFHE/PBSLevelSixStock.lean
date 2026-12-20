module
public import FormalProof4FHE.TFHE.PBSLevelSixRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSix
open Double Triple.Dormant Transcript Harmonic
open TwoWeights (tuned)
open scoped Classical
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (os : List Op)
open Sparse (issued)
set_option exponentiation.threshold 18000
local notation "G" => os.length
local notation "op" => ((0,0) : Op)
local notation "L" => os.reverse

theorem linked (d : ℕ) {p q : ℕ} (Hq : Hybrid.Budget d p q)
    (hg : 5325 ≤ G) (hn : G ≤ 5517) (hl : Fiber.linked os) (hb : ∀ o ∈ os, o = op) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      risk rows bits t os + G * (1/2^p) + 231/2^40 := by
  have hu : (G:ℝ) ≤ 5517 := by exact_mod_cast hn
  linarith only [hu,TwoWeights.arbitrary tuned rows bits t os d Hq,account rows bits t os hn,
    tape rows bits t os hn hg hl hb,Distance.base72 rows bits t os hl (by omega)]

theorem probability (d : ℕ) {p q : ℕ} (Hq : Hybrid.Budget d p q)
    (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      risk rows bits t (chain g) + g * (1/2^p) + 231/2^40 := by
  have hh := linked rows bits t (chain g) d Hq (by simpa [chain]) (by simpa [chain])
    (Fiber.self_linked g) (fun _ ho => (List.mem_replicate.mp ho).2)
  rwa [show (chain g).length = g by simp [chain]] at hh

theorem subset {v : ℕ} (cs : Fin v → Cipher) : finer cs ⊆ Arc.finer cs := by
  intro b hb
  obtain ⟨h,hh⟩ := Finset.mem_filter.mp hb
  refine Finset.mem_filter.mpr ⟨(TwoWeights.inside tuned cs b h).1,fun hg => hh fun j => ?_⟩
  exact dvd_trans (by decide : 2^(16-6) ∣ (2:ℕ)^(16-5)) (hg j)
end Circuit.LevelSix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
