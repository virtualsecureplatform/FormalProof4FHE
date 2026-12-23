module
public import FormalProof4FHE.TFHE.PBSOffsetTotal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Offset
open Triple.Dormant Transcript ColumnLaw
open Logged (Cells played sample)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Hybrid.Bits) (f : Hybrid.Registers) (o : Op) (bs : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op)

open Endpoint (sharedMass idealMass prefixes)

/-- Every entry is an average of signed fixed-request counts, summed
only over records on which this prefix ends with the first miss. -/
def entry :=
  ∑ i, effect S E i (Logged.plan t k f bs) (Endpoint.first t d k v f bs)

theorem split :
    Hybrid.risk t d k v f os = idealMass t k f os.reverse (Endpoint.miss t d k v f os.reverse) +
      prefixes (entry t d k v f) os := by
  have h := Endpoint.decompose t d k v f (entry t d k v f)
    (fun b => identity S E (Logged.plan t k f b) (Endpoint.first t d k v f b)
      (Logged.prior t k f b)) os
  simp only [sharedMass,Endpoint.miss,Endpoint.real_iff,List.reverse_reverse] at h
  exact h

theorem comparison :
    idealMass t k f os.reverse (Endpoint.miss t d k v f os.reverse) ≤
      1 - Hybrid.weight t d k v f os (fun _ => 1) := by
  have ht := Logged.survival t d k v f os.reverse
  rw [List.reverse_reverse] at ht
  rw [le_sub_iff_add_le,←ht,idealMass,←Finset.expect_add_distrib]
  apply Finset.expect_le Finset.univ_nonempty
  intro z _
  let y := sample t k f os.reverse z
  by_cases hh : Logged.safe t d k v f os.reverse y
  · have hn : ¬Endpoint.miss t d k v f os.reverse y :=
      not_not.mpr (Endpoint.sufficient t d k v f os.reverse y hh)
    rw [flag_true hh,flag_false hn,zero_add]
  rw [flag_false hh,add_zero]
  unfold flag
  split <;> norm_num

def baseline :=
  Hybrid.mean rows fun a : Hybrid.Base n =>
    idealMass t a.1 (Hybrid.input bits a) os.reverse
      (Endpoint.miss t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os.reverse)

def correction :=
  Hybrid.mean rows fun a : Hybrid.Base n =>
    prefixes (entry t d a.1 (Hybrid.source bits) (Hybrid.input bits a)) os

theorem exact_risk (hd : 42 ≤ d) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) =
      baseline t d bits rows os + correction t d bits rows os := by
  rw [Hybrid.experiment t d bits rows hd os]
  unfold Hybrid.tailMean
  simp only [Hybrid.tailRisk,Hybrid.weight,logic,split,Hybrid.mean_add]
  rfl

theorem base_le {p q : ℕ} (H : Hybrid.Budget d p q) :
    baseline t d bits rows os ≤ os.length * (1/2^p) :=
  (Hybrid.mean_le rows (fun a : Hybrid.Base n => comparison t d a.1
    (Hybrid.source bits) (Hybrid.input bits a) os)).trans
      (Logged.loss_bound t d bits rows H os)
end Circuit.Offset
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
