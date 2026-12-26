module
public import FormalProof4FHE.TFHE.PBSLifetimeCertificate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Lifetime
open Double Triple.Dormant Hybrid Visits
open Merge (Frame)
variable {n : ℕ} (t : Twiddles) (d : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable {D : Type} (g : View n D) (bad : D → Prop)
variable (os : List Op) (o : Op) (x : Hybrid.Base n) (W : SwitchMasks)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
variable (p q r : ℕ) (tail : List Op)
local notation "N" => (tail++os)


local notation "T" => Visits.rotation bits
local notation "I" => Visits.wrong t d
variable (a : ℕ)
local notation "w" => Backward.weight
local notation "ℍ" => Backward.harmonic

variable (f : Fin 1 → Bool)

/-- A single finite inequality. Neither the test nor its horizon
depends on the length to be certified. -/
def condition :=
  overlap t d f rows (Visits.rotation f) (chain 5207) p q 41 (chain (2^40-5207)) 7 ≤
    1/(10*2^40)

theorem self_suffix {u v : ℕ} (h : u ≤ v) : chain u <:+ chain v := by
  refine ⟨chain (v-u),?_⟩
  rw [show chain (v-u) ++ chain u = chain (v-u+u) from (List.replicate_add ..).symm,
    Nat.sub_add_cancel h]

theorem self (H : Hybrid.Budget d p q) (hr : 41 ≤ p) (hu : d ≤ 69)
    (hc : condition t d rows p q f) (m : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure f t d (chain m))) ≤ m * (1/2^40) := by
  have hs (k : ℕ) : (chain k).length = k := List.length_replicate
  by_cases he : m ≤ 5239
  · have ha : Visits.enough t d f rows (chain m) p q := fun h => by rw [hs] at h;omega
    exact Visits.repeat_bound t d rows p q f H hr hu m ha
  by_cases hm : 2^40 ≤ m
  · have ha := Sieve.reset f t d rows (chain m) H.low hu
      (Or.inr (Or.inr (by rw [hs];exact hm)))
    simpa only [hs] using ha
  have hg : (chain (2^40-5207) ++ chain 5207).length ≤ 2^40 := by
    rw [List.length_append,hs,hs]
    omega
  have ht := linked_prefixes t d f rows (chain 5207) p q (chain (2^40-5207)) H hr hu
    (Fiber.self_linked _) (hs _) hg hc
    (self_suffix (u:=m-5207) (by omega))
  rw [show chain (m-5207) ++ chain 5207 = chain (m-5207+5207) from
    (List.replicate_add ..).symm,Nat.sub_add_cancel (by omega),hs] at ht
  exact ht

theorem self42 (hc : condition t 42 rows 190 193 f) (m : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure f t 42 (chain m))) ≤ m * (1/2^40) :=
  self t 42 rows _ _ f Hybrid.budget42 (by decide) (by decide) hc m

theorem self44 (hc : condition t 44 rows 184 195 f) (m : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure f t 44 (chain m))) ≤ m * (1/2^40) :=
  self t 44 rows _ _ f Hybrid.budget44 (by decide) (by decide) hc m

theorem self48 (hc : condition t 48 rows 148 159 f) (m : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure f t 48 (chain m))) ≤ m * (1/2^40) :=
  self t 48 rows _ _ f Hybrid.budget48 (by decide) (by decide) hc m
end Circuit.Lifetime
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
