module
public import FormalProof4FHE.TFHE.PBSMinorPair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber

/-- Two nonzero signed requests either agree up to sign or admit two
small directions that vary each mask independently by multiples of two. -/
theorem split (x y : Cipher) (hx : active x) (hy : active y) (hn : ¬ multiple x y) :
    ∃ d e, splitPair x y d e := by
  obtain ⟨d,hd,hx⟩ := unit x hx
  obtain ⟨a,ha,hy'⟩ := hd y
  have hp : ¬∀ e, tiny e → coeff y e = (a:Z) * coeff x e :=
    fun h => hn (proportional hy a ha h)
  push Not at hp
  obtain ⟨e,he,hne⟩ := hp
  obtain ⟨b,hb,he₁⟩ := he x
  obtain ⟨c,hc,he₂⟩ := he y
  rw [he₁,he₂] at hne
  obtain ⟨u,hu,heq⟩ := factor a b c ha hb hc hne
  have hm (z : ℤ) (hz : |z| ≤ 1) : |u*z| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hu hz (abs_nonneg _) (by decide)).trans (by decide)
  have hh : (u:Z) * (c - (a:Z)*b) = 2 := by
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_ofNat] using congrArg (fun n : ℤ => (n:Z)) heq
  refine ⟨_,_,cap d e hd he (u*c) (-(u*a)) (hm _ hc) (by rw [abs_neg];exact hm _ ha),
    cap d e hd he (-(u*b)) u (by rw [abs_neg];exact hm _ hb) hu,?_,?_,?_,?_⟩
  all_goals simp only [lin_eval,Int.cast_mul,Int.cast_neg,hx,hy',he₁,he₂]
  · rw [←hh];ring
  · ring
  · ring
  rw [←hh];ring

def reducer (x y : Cipher) (d e : Direction) (v : Direction) :=
  lin 2 1 v (lin (-coeff x v) (-coeff y v) d e)

theorem project (x y z : Cipher) (d e v : Direction) :
    coeff z (reducer x y d e v) =
      2*coeff z v - coeff z d * coeff x v - coeff z e * coeff y v := by
  rw [reducer,lin_eval,lin_eval]
  ring

def nullPair (x y : Cipher) (d e : Direction) := capped d ∧ capped e ∧
  ∀ v, coeff x (reducer x y d e v) = 0 ∧ coeff y (reducer x y d e v) = 0

theorem elim {x y : Cipher} {d e : Direction} (h : splitPair x y d e) : nullPair x y d e := by
  obtain ⟨hd,he,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨hd,he,fun v => by rw [project,project,h₁,h₂,h₃,h₄];constructor <;> ring⟩

theorem parallel_null (x y : Cipher) (h : multiple x y) {d : Direction}
    (hd : tiny d) (hx : coeff x d = 1) : nullPair x y (lin 2 0 d d) 0 := by
  refine ⟨cap d d hd hd 2 0 (by decide) (by decide),
    fun c => ⟨0,by decide,by rw [zero,Int.cast_zero]⟩,fun v => ?_⟩
  rw [project,project,lin_eval,lin_eval,zero,zero,hx]
  rcases h with h|h <;> rw [h] <;> simp [hx]

theorem parallel (x y : Cipher) (hx : active x) (h : multiple x y) :
    ∃ d, nullPair x y d 0 := by
  obtain ⟨d,hd,hx⟩ := unit x hx
  exact ⟨_,parallel_null x y h hd hx⟩
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
