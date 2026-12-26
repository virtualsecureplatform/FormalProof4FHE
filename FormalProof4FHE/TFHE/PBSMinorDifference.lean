module
public import FormalProof4FHE.TFHE.PBSMinorSplit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber

def difference (x y z w : Cipher) :=
  ∃ v, coeff x v = 0 ∧ coeff y v = 0 ∧ coeff z v - coeff w v = 64

theorem small_scale (a : ℤ) (ha : |a| ≤ 20) (hn : (a:Z) ≠ 0) : ∃ u : Z, u * (a:Z) = 64 := by
  rcases Pivot.order (a:Z) 64 with h|h
  · obtain ⟨u,hu⟩ := h
    exact ⟨u,by rw [mul_comm,←hu]⟩
  obtain ⟨u,hu⟩ := h
  have he := congrArg Fin.val hu
  rw [Fin.val_mul,Fin.val_intCast] at he
  change (a % 65536).toNat = (64*u.val)%65536 at he
  rw [abs_le] at ha
  have ha0 : a = 0 := by omega
  exact False.elim (hn (by rw [ha0,Int.cast_zero]))

theorem short (x y z : Cipher) {d e v : Direction} (h : nullPair x y d e) (hv : tiny v) :
    ∃ a : ℤ, |a| ≤ 10 ∧ coeff z (reducer x y d e v) = (a:Z) := by
  obtain ⟨a,ha,he₁⟩ := hv x
  obtain ⟨b,hb,he₂⟩ := hv y
  obtain ⟨c,hc,he₃⟩ := hv z
  obtain ⟨p,hp,he₄⟩ := h.1 z
  obtain ⟨q,hq,he₅⟩ := h.2.1 z
  refine ⟨2*c-p*a-q*b,?_,?_⟩
  · have hs : |p*a| ≤ 4 := by
      rw [abs_mul]
      exact (mul_le_mul hp ha (abs_nonneg _) (by decide)).trans (by decide)
    have ht : |q*b| ≤ 4 := by
      rw [abs_mul]
      exact (mul_le_mul hq hb (abs_nonneg _) (by decide)).trans (by decide)
    rw [abs_le] at hs ht hc ⊢
    omega
  rw [project,he₁,he₂,he₃,he₄,he₅]
  push_cast
  rfl

theorem equal_on_null (x y z w : Cipher) {d e v : Direction} (h : nullPair x y d e)
    (hn : ¬difference x y z w) (hv : tiny v) :
    coeff z (reducer x y d e v) = coeff w (reducer x y d e v) := by
  obtain ⟨a,ha,he⟩ := short x y z h hv
  obtain ⟨b,hb,hf⟩ := short x y w h hv
  by_contra ne
  rw [he,hf] at ne
  obtain ⟨u,hu⟩ := small_scale (a-b) ((abs_sub _ _).trans (add_le_add ha hb))
    (by rw [Int.cast_sub];exact sub_ne_zero.mpr ne)
  obtain ⟨hx,hy⟩ := h.2.2 v
  refine hn ⟨History.adjust 0 (reducer x y d e v) u,?_,?_,?_⟩
  · rw [History.linear,zero,hx,mul_zero,add_zero]
  · rw [History.linear,zero,hy,mul_zero,add_zero]
  rw [History.linear,History.linear,zero,zero,he,hf,zero_add,zero_add,←mul_sub,
    ←Int.cast_sub,hu]
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
