module
public import FormalProof4FHE.TFHE.PBSParallelClean
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parallel
open Double Triple.Dormant Fiber Minor TwoStep
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState representative)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k
open Basin (Bins price)
variable (a b : Frame)
variable (s : Z) (u : Vector) (v : Bins) (p : ℝ)

def target (b : Frame) :=
  clean t k r R b ∧ price b.2 ≤ p ∧
  (∀ d, coeff (follow t b k R r) d = s * coeff x d) ∧
    ∃ V, readout S r R x V = u ∧ Transport.angles (readout S r R (follow t b k R r) V) = v

theorem same_result {V : SwitchMasks} (h : ∀ d, coeff y d = s * coeff x d)
    (he : readout S r R x W = readout S r R x V) :
    readout S r R y W = readout S r R y V := by
  funext i
  have hw := Minor.scale S r R x y W h i
  have hv := Minor.scale S r R x y V h i
  simp only [Minor.change,he,Pi.sub_apply] at hw hv
  exact sub_left_inj.mp (hw.trans hv.symm)

theorem tracks (ha : target t k r R x s u v p a) (hb : target t k r R x s u v p b) :
    identical (history t k r a) (history t k r b) R stock.n := by
  obtain ⟨ha,_,h₁,V,hV,hv⟩ := ha
  obtain ⟨_,_,h₂,U,hU,hu⟩ := hb
  have he := same_result k r R x (follow t b k R r) V s h₂ (hV.trans hU.symm)
  exact recover t k r R V a b ha (funext fun d => (h₁ d).trans (h₂ d).symm)
    (hv.trans (by rw [he,hu]))

theorem per_cell (hp : 0 ≤ p) (i : Fin 2048) :
    (𝔼 z : Bins, flag (target t k r R x s u v p (i,z))) ≤ p := by
  by_cases h : ∃ z, target t k r R x s u v p (i,z)
  · obtain ⟨z,hz⟩ := h
    refine le_trans ?_ ((Basin.selected S t r i i z R).trans hz.2.1)
    exact Finset.expect_le_expect fun w _ => monoFlag fun hw =>
      ⟨tracks t k r R x (i,w) (i,z) s u v p hw hz,hw.1.1,hz.1.1⟩
  simp only [not_exists.mp h _,flag_false not_false,Fintype.expect_const]
  exact hp

theorem count (hp : 0 ≤ p) : (𝔼 b, flag (target t k r R x s u v p b)) ≤ p := by
  rw [←Finset.univ_product_univ,Finset.expect_product]
  exact Finset.expect_le Finset.univ_nonempty fun i _ => per_cell t k r R x s u v p hp i
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
