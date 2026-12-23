module
public import FormalProof4FHE.TFHE.PBSSparseSigns
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
open Harmonic (requests Tuple)
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (k : Tuple n)

open Signed (Fingerprint marks)
open Pivot (Site)

def menus (j : Fin n) (b : ℕ) :=
  (earlier j b).image fun I => -(∑ a ∈ I, bitRow (cs a))

def signed (A : Finset Bits) : Finset Fingerprint :=
  (A ×ˢ (Finset.univ : Finset Signs)).image fun p => liftMap p.1 p.2

theorem menu_size (j : Fin n) (b : ℕ) : (menus cs j b).card ≤ (earlier j b).card :=
  Finset.card_image_le

theorem signed_size (A : Finset Bits) : (signed A).card ≤ A.card * 2^2758 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_univ,sign_count]

theorem image₂ {α β γ : Type} [Fintype β] [DecidableEq γ]
    (f : α → β → γ) (A : Finset α) (a : α) (b : β) (ha : a ∈ A) :
    f a b ∈ (A ×ˢ (Finset.univ : Finset β)).image (fun p => f p.1 p.2) :=
  Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,Finset.mem_univ b⟩,rfl⟩

theorem listed {c : Cipher} {A : Finset Bits} (h : bitRow c ∈ A) : marks c ∈ signed A := by
  rw [←lifts c]
  exact image₂ liftMap A (bitRow c) (signs c) h

theorem member (j : Fin n) (b : ℕ) :
    matchAt cs j b ↔ bitRow (cs j) ∈ menus cs j b := by
  simp only [matchAt,menus,Finset.mem_image,eq_comm]

theorem earlier_only (j : Fin n) (b : ℕ) {cs' : Fin n → Cipher}
    (h : ∀ a, a < j → cs a = cs' a) : menus cs j b = menus cs' j b := by
  refine Finset.image_congr ?_
  intro I hi
  have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp hi).1
  exact congrArg Neg.neg (Finset.sum_congr rfl fun a ha =>
    congrArg bitRow (h a (Finset.mem_Iio.mp (hs ha))))

theorem first (j : Fin n) (b : ℕ) (hz : j.val = 0) (h : matchAt cs j b) :
    ¬ active (cs j) := by
  obtain ⟨I,hi,he⟩ := h
  have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp hi).1
  have hI : I = ∅ := Finset.eq_empty_of_forall_notMem fun a ha =>
    Nat.not_lt_zero a.val (hz ▸ (show a.val < j.val from (show a < j from Finset.mem_Iio.mp (hs ha))))
  rw [hI,Finset.sum_empty,neg_zero] at he
  intro ha
  let d := Response.pivot (cs j)
  have hd' : bitRow (cs j) d = 0 := congrFun he d
  rw [bitRow,Response.unit _ ha,map_one] at hd'
  exact one_ne_zero hd'
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
