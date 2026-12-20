module
public import FormalProof4FHE.TFHE.PBSDiagonalDigits
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Diagonal
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
def approx (a : ℤ) := expandedWord a 2 7
def coarse (a : ℤ) := ∑ i, signedDigit 2 7 a i * (4:ℤ)^i.val

theorem scaled (a : ℤ) : approx a = coarse a * 262144 := by
  rw [approx,←signedDigit_sum,coarse,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  norm_num [Words.gadget]
  ring

theorem recover {a b c d : ℤ} (ht : Rectangle.tag a + Rectangle.tag b = Rectangle.tag c + Rectangle.tag d)
    (hs : signs a = signs c)
    (he : approx b - 2*approx a ≡ approx d - 2*approx c [ZMOD 2^32]) :
    approx a = approx c := by
  have hm : delta (coarse a) (coarse b) (coarse c) (coarse d) % (4^7) = 0 := by
    simp only [scaled,Int.ModEq] at he
    unfold delta
    omega
  let f (a : ℤ) := signedDigit 2 7 a
  have hp : ∑ i, delta (f a i) (f b i) (f c i) (f d i) * 4^i.val =
      delta (coarse a) (coarse b) (coarse c) (coarse d) := by
    simp only [coarse,delta,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold f;ring
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero hm
  have he' := digits 7 (f a) (f b) (f c) (f d) k (same ht hs) (hp.trans hk)
  have hf : f a = f c := funext fun i => (he' i).1
  rw [scaled,scaled,coarse,coarse]
  change (∑ i, f a i * (4:ℤ)^i.val) * _ = _
  rw [hf]

def residue (a u : ℤ) := -131072 ≤ u ∧ u < 131072 ∧ a-approx a ≡ u [ZMOD 2^32]

def carry (y u : ℤ) := (2*y+2*u+131072)/262144

theorem coarse_pair {a b y u v : ℤ} (h : b = 2*a+2*y)
    (ha : residue a u) (hb : residue b v) :
    approx b - 2*approx a ≡ carry y u * 262144 [ZMOD 2^32] := by
  obtain ⟨_,_,ha⟩ := ha
  obtain ⟨hv,hv',hb⟩ := hb
  rw [scaled,Int.ModEq] at ha hb
  rw [scaled,scaled,Int.ModEq,carry]
  omega
end Circuit.Diagonal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
