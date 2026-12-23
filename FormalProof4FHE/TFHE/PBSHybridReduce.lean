module
public import FormalProof4FHE.TFHE.PBSHybridKnown
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows
variable {p q : ℕ}
local notation "P" => stockLaw rows (n+1)

def goal := ∀ os : List Op,
  (P).real (Set.ofPred (Tilt.failure bits t d os)) ≤
    (Cone.distinct n os).length * (1/2^40)

def remaining (slack : List Op → ℝ) :=
  ∀ os : List Op, pending n os → shared t d bits rows os ≤ os.length * (1/2^40) - slack os

theorem reduce (hd : 42 ≤ d) (hu : d ≤ 84)
    (h : ∀ os : List Op, pending n os → (P).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^40)) : goal t d bits rows := by
  intro os
  refine (measureReal_mono fun v hv => Profile.compact bits t hd os v hv).trans ?_
  by_cases hg : pending n (Cone.distinct n os)
  · exact h _ hg
  exact settled t d bits rows _ hd hu (Chronology.cache n os).1 (Chronology.distinct n os) hg

theorem exact_test (hd : 42 ≤ d) (hu : d ≤ 84) :
    goal t d bits rows ↔ remaining t d bits rows (localCost t d bits rows) := by
  constructor
  · intro h os _
    rw [le_sub_iff_add_le,add_comm,← identity t d bits rows hd]
    exact (h os).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Chronology.size _ _))
      (by positivity))
  intro h
  apply reduce t d bits rows hd hu
  intro os hg
  rw [identity t d bits rows hd,add_comm]
  exact le_sub_iff_add_le.mp (h os hg)

theorem upper (H : Budget d p q) (hu : d ≤ 84)
    (h : remaining t d bits rows (fun os => estimate p q (pairs os) os.length)) :
    goal t d bits rows := by
  apply reduce t d bits rows H.low hu
  exact fun os hg => sufficient t d bits rows os H (h os hg)

theorem lower (H : Budget d p q) (hu : d ≤ 84) (h : goal t d bits rows) :
    remaining t d bits rows (fun _ => 0) := by
  intro os hg
  exact ((exact_test t d bits rows H.low hu).mp h os hg).trans
    (sub_le_sub_left (local_bound t d bits rows os H).1 _)

def condition (p : ℕ) :=
  ∀ os : List Op, pending n os →
    shared t d bits rows os ≤ os.length * (1/2^40 - 1/2^p)

theorem certify (H : Budget d p q) (hu : d ≤ 84) (h : condition t d bits rows p) :
    goal t d bits rows := by
  apply reduce t d bits rows H.low hu
  exact fun os hg => uniform_sufficient t d bits rows os H (h os hg)
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
