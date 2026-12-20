module
public import FormalProof4FHE.TFHE.PBSLogLimitGap
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LogLimit
open Triple.Dormant Transcript
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool)
variable (rows : RowLaws stock) (os : List Op)
open Logged (loss missing)

set_option exponentiation.threshold 2048 in
theorem shortfall (hn : 8020 ≤ os.length) {δ : ℝ} (hδ : 0 ≤ δ) (a : Hybrid.Base n) :
    1 ≤ loss t d bits os a +
        missing t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os δ +
          (1/2^1380 + 630*(4096^os.length*δ)) := by
  let v := Hybrid.source bits
  let f := Hybrid.input bits a
  let k := a.1
  let Y := Logged.sample t k f os.reverse
  let G z := Logged.safe t d k v f os.reverse (Y z)
  let H z := Logged.covered t k f os.reverse δ (Y z)
  have hs : (𝔼 z, flag (H z)) ≤ 1/2^1380 + 630*(4096^os.length*δ) := by
    have hu := small (Logged.setup k) (Logged.errors k) (Logged.plan t k f os.reverse)
      (Logged.prior t k f os.reverse) (by simpa only [List.length_reverse] using hn) hδ
    refine hu.trans_eq ?_
    rw [List.length_reverse]
  have hl : (𝔼 z, flag (G z)) = Hybrid.weight t d k v f os (fun _ => 1) := by
    have hu := Logged.survival t d k v f os.reverse
    rw [List.reverse_reverse] at hu
    exact hu
  have hq : (𝔼 z, flag (G z)) ≤ (𝔼 z, flag (G z ∧ ¬H z)) + (𝔼 z, flag (H z)) := by
    rw [←Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun z _ => flag_union fun hg => ?_
    exact or_iff_not_imp_right.mpr fun hh => ⟨hg,hh⟩
  change 1 ≤ (1 - Hybrid.weight t d k v f os (fun _ => 1)) +
    (𝔼 z, flag (G z ∧ ¬H z)) + _
  linarith only [hs,hl,hq]
end Circuit.LogLimit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
