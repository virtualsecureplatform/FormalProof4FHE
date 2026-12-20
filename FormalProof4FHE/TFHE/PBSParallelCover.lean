module
public import FormalProof4FHE.TFHE.PBSParallelLink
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

def sign (z : Bool) : Z := if z then 1 else -1

def ordered (p : ℝ) (b : Frame) (W : SwitchMasks) :=
  let y := follow t b k R r
  active x ∧ multiple x y ∧ clean t k r R b ∧ price b.2 ≤ p ∧ rigid t k r R x y W

def linked (p : ℝ) (b : Frame) (u : Vector) :=
  ∃ z : Bool × Bins,
    target t k r R x (sign z.1) u z.2 p b ∧ ∃ c, test t k r R x c u z.2

theorem include_match (h : ordered t k r R x p b W) (hu : readout S r R x W = u) :
    linked t k r R x p b u := by
  obtain ⟨hx,hm,hc,hp,hr⟩ := h
  have he : ∃ z, ∀ d, coeff (follow t b k R r) d = sign z * coeff x d := by
    rcases hm with h|h
    · exact ⟨true,fun d => by simp [sign,h]⟩
    exact ⟨false,fun d => by simp [sign,h]⟩
  obtain ⟨z,hz⟩ := he
  exact ⟨(z,Transport.angles (readout S r R (follow t b k R r) W)),
    ⟨hc,hp,hz,W,hu,rfl⟩,link t k r R _ _ W u _ hx hm hr hu rfl⟩

theorem cover :
    (𝔼 V, flag (ordered t k r R x p b V)) ≤ 𝔼 a, flag (linked t k r R x p b a) := by
  by_cases hx : active x
  · rw [Response.conditional (withRing S R) (keyErrors r) x hx
      (fun _ V => flag (ordered t k r R x p b V))]
    refine Finset.expect_le_expect fun w _ => Finset.expect_le Finset.univ_nonempty
      fun V _ => monoFlag fun h => ?_
    exact include_match t k r R x _ b w p h (Response.realizes _ _ x hx w V)
  simp only [ordered,hx,false_and,flag_false not_false,Fintype.expect_const]
  exact Finset.expect_nonneg fun _ _ => flag_nonneg _

theorem shown (hp : 0 ≤ p) :
    (𝔼 b, flag (linked t k r R x p b u)) ≤
      p * ∑ z : Bool × Bins, flag (∃ c, test t k r R x c u z.2) := by
  refine le_trans (Finset.expect_le_expect fun b _ =>
    union_flags (fun z : Bool × Bins => target t k r R x (sign z.1) u z.2 p b ∧
      ∃ c, test t k r R x c u z.2)) ?_
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases h : ∃ c, test t k r R x c u z.2
  · simp only [h,and_true,flag_true trivial,mul_one]
    exact count t k r R x _ _ _ _ hp
  simp only [h,and_false,flag_false not_false,Fintype.expect_const,mul_zero,le_refl]
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
