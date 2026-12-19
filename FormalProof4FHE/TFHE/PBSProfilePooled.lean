module
public import FormalProof4FHE.TFHE.PBSProfileBlind
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
variable {n d : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock)
    (os : List Op)
local notation "μ" => stockLaw rows (n+1)
local notation "P" => first bits t
local notation "L" => steps os
local notation "A" => tally (hits μ P (address bits t)) L
local notation "R" => tally (hits μ P (readout bits t)) L
local notation "QA" => tally (allHits (addressLaw rows n) (target bits t)) L
local notation "QR" => tally (allHits (blindLaw rows n) (blind bits)) L

/-- Both costs are measured after adding the masses over all instructions.
They do not require a separate conditional-law bound at each instruction. -/
def loss (k l : ℝ) := excess A QA k + excess R QR l

def switchPairs := pairs A QA
def anglePairs := pairs R QR

theorem weighted {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) :
    (μ).real (Set.ofPred (report bits t d os)) ≤
      k * (os.length * Address.bill d) + l * (os.length * Dense.bill d) +
      loss bits t rows os k l := by
  have ha := compare μ (addressLaw rows n) L P (address bits t) (target bits t)
    (Address.alert d) hk (address_ref bits t rows d)
  have hr := compare μ (blindLaw rows n) L P (readout bits t) (blind bits)
    (alarm t d) hl (blind_ref bits t rows d)
  rw [length] at ha hr
  refine (measureReal_union_le _ _).trans ((add_le_add ha hr).trans_eq ?_)
  rw [loss,add_add_add_comm]

theorem paired {a b c : ℕ} (ha : Address.bill d ≤ 1/2^a) (hb : Dense.bill d ≤ 1/2^b)
    (hs : switchPairs bits t rows os * 2^(2*c) ≤ os.length * 2^a)
    (hr : anglePairs bits t rows os * 2^(2*c) ≤ os.length * 2^b) :
    (μ).real (Set.ofPred (report bits t d os)) ≤ os.length * (1/2^c) + os.length * (1/2^c) := by
  rw [← length os] at hs hr ⊢
  exact (measureReal_union_le _ _).trans (add_le_add
    (power μ (addressLaw rows n) L P (address bits t) (target bits t) (Address.alert d)
      (fun j => (address_ref bits t rows d j).trans ha) (address_support bits t rows) hs)
    (power μ (blindLaw rows n) L P (readout bits t) (blind bits) (alarm t d)
      (fun j => (blind_ref bits t rows d j).trans hb) (blind_support bits t rows) hr))
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
