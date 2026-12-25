module
public import FormalProof4FHE.HasteBoots.WhirMultiReplay
public import FormalProof4FHE.HasteBoots.WhirMultiSecurity

@[expose] public section
/-! Reserve one unit for setup while expanding the submission allowance. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiCapacity
open InputIndexedOracle MeasureTheory
open WhirHonestWorkScale (estimate fits large)
open WhirHonestStreamPrice (cap)
open WhirMultiCompose (Valid Down)
noncomputable section

def volume (W : ℕ) := min (435000000000 * W + cap) 245000000000000000000000000

theorem price (W V : ℕ) (lo : 256 ≤ W)
    (linear : V ≤ 435000000000 * W + 110580000000000)
    (top : V ≤ 245000000000000000000000000) :
    estimate (W + V) W ≤ ((W - 1 : ℕ) : ENNReal) / 2^128 := by
  have unit : W - 1 + 1 = W := by omega
  by_cases small : W ≤ 2^120
  · apply fits
    have ww := Nat.mul_le_mul_left W small
    have wv := Nat.mul_le_mul_left W top
    by_cases short : W ≤ 65536
    · have tiny : V ≤ 2^56 := by omega
      have lin : V ≤ 2^40 * W := by omega
      have square := Nat.mul_le_mul tiny lin
      linarith only [lo,lin,ww,wv,square,unit]
    · have big : 65536 ≤ W := by omega
      have mid : V ≤ 440000000000 * W := by omega
      have square := Nat.mul_le_mul top mid
      linarith only [big,mid,ww,wv,square,unit]
  · refine le_trans ?_ (large (W + V) (W-1) (by omega))
    unfold estimate
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right ..)) bot_le)

def paid (W q _v n : ℕ) := q + 256*n ≤ W ∧ n ≤ 2^41

theorem down (W : ℕ) : Down (paid W) :=
  fun _ _ _ _ le h => ⟨(Nat.add_le_add_right le _).trans h.1,h.2⟩

theorem allowance (W q v n : ℕ) (hv : v ≤ n * cap) (h : paid W q v n) :
    q + v ≤ W + volume W - cap ∧ q + n * 71 ≤ W := by
  obtain ⟨paidQ,small⟩ := h
  have lim : n * cap + cap ≤ volume W := by
    unfold volume cap
    exact le_min (by omega) (by omega)
  have left : q + v ≤ W + volume W - cap := by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_assoc]
    exact Nat.add_le_add (by omega) ((Nat.add_le_add_right hv _).trans lim)
  exact ⟨left,by omega⟩

theorem valid (W : ℕ) (hi : W ≤ 2^128) : Valid W (paid W) := by
  intro r parse s size
  rcases Set.eq_empty_or_nonempty (WhirMultiBound.event r parse s (paid W)) with empty|⟨w,q,v,n,h,paidQ,_⟩
  · rw [empty,measure_empty];exact zero_le
  have pos := (WhirMultiGame.counts r parse w h).1
  have lo : 256 ≤ W := by omega
  have top : volume W ≤ 245000000000000000000000000 := min_le_right (435000000000 * W + cap) (245000000000000000000000000)
  have base : cap ≤ volume W :=
    le_min (Nat.le_add_left ..) (by decide : cap ≤ 245000000000000000000000000)
  have eq : W + volume W - cap + cap = W + volume W :=
    Nat.sub_add_cancel (base.trans (Nat.le_add_left ..))
  have room : W + volume W - cap + cap ≤ 2^128 + 2^120 := by
    rw [eq]
    exact Nat.add_le_add hi (top.trans (by decide))
  have bd := WhirMultiReplay.ranked r parse s size (W + volume W - cap) W
    room (paid W) (fun i j k _ le pay => allowance W i j k le pay)
  rw [eq] at bd
  exact bd.trans (price W _ lo (min_le_left (435000000000*W+cap) _) top)

end
end FormalProof4FHE.HasteBoots.WhirMultiCapacity
