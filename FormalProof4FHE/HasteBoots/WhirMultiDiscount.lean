module
public import FormalProof4FHE.HasteBoots.WhirMultiReplay
public import FormalProof4FHE.HasteBoots.WhirMultiSecurity

@[expose] public section
/-! Reserve one unit for setup while reducing the submission fee. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiDiscount
open InputIndexedOracle MeasureTheory
open WhirHonestWorkScale (estimate fits large)
open WhirHonestStreamPrice (cap)
open WhirMultiCompose (Valid Down)
noncomputable section

def volume (W : ℕ) := min (2^43 * W + cap) (2^81)
def trials (W : ℕ) := min (71 * W / 13) (W + volume W)

theorem price (W V T : ℕ) (lo : 13 ≤ W)
    (linear : V ≤ 2^43 * W + 110580000000000) (top : V ≤ 2^81)
    (t : 13 * T ≤ 71 * W) (le : T ≤ W + V) :
    estimate (W + V) T ≤ ((W - 1 : ℕ) : ENNReal) / 2^128 := by
  have unit : W - 1 + 1 = W := by omega
  by_cases small : W ≤ 2^120
  · apply fits
    have ww := Nat.mul_le_mul_left W small
    have wv := Nat.mul_le_mul_left W top
    have linearW : V ≤ 2^44 * W := by omega
    by_cases short : W ≤ 256
    · have tiny : V ≤ 2^52 := by omega
      have square := Nat.mul_le_mul tiny linearW
      linarith only [lo,linearW,ww,wv,square,unit,t]
    · have big : 256 ≤ W := by omega
      have mid : V ≤ (2^43 + 2^39) * W := by omega
      have square := Nat.mul_le_mul top mid
      linarith only [big,mid,ww,wv,square,unit,t]
  · refine le_trans ?_ (large (W + V) (W-1) (by omega))
    unfold estimate
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr le) bot_le)

def paid (W q _v n : ℕ) := q + 13*n ≤ W ∧ n ≤ 2^34

theorem down (W : ℕ) : Down (paid W) :=
  fun _ _ _ _ le h => ⟨(Nat.add_le_add_right le _).trans h.1,h.2⟩

theorem allowance (W q v n : ℕ) (hv : v ≤ n * cap) (h : paid W q v n) :
    q + v ≤ W + volume W - cap ∧ q + n * 71 ≤ trials W := by
  obtain ⟨paidQ,small⟩ := h
  have lim : n * cap + cap ≤ volume W := by
    unfold volume cap
    exact le_min (by omega) (by omega)
  have left : q + v ≤ W + volume W - cap := by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_assoc]
    exact Nat.add_le_add (by omega) ((Nat.add_le_add_right hv _).trans lim)
  refine ⟨left,le_min ?_ ?_⟩
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < 13)]
    omega
  · have h : n * 71 ≤ n * cap := Nat.mul_le_mul_left n (by decide)
    exact Nat.add_le_add (by omega) (h.trans ((Nat.le_add_right ..).trans lim))

theorem valid (W : ℕ) (hi : W ≤ 2^128) : Valid W (paid W) := by
  intro r parse s size
  rcases Set.eq_empty_or_nonempty (WhirMultiBound.event r parse s (paid W)) with empty|⟨w,q,v,n,h,paidQ,_⟩
  · rw [empty,measure_empty];exact zero_le
  have pos := (WhirMultiGame.counts r parse w h).1
  have lo : 13 ≤ W := by omega
  have top : volume W ≤ 2^81 := min_le_right (2^43 * W + cap) (2^81)
  have base : cap ≤ volume W :=
    le_min (Nat.le_add_left ..) (by decide : cap ≤ 2^81)
  have eq : W + volume W - cap + cap = W + volume W :=
    Nat.sub_add_cancel (base.trans (Nat.le_add_left ..))
  have room : W + volume W - cap + cap ≤ 2^128 + 2^120 := by
    rw [eq]
    exact Nat.add_le_add hi (top.trans (by decide))
  have bd := WhirMultiReplay.ranked r parse s size (W + volume W - cap) (trials W)
    room (paid W) (fun i j k _ le pay => allowance W i j k le pay)
  rw [eq] at bd
  have nt : trials W ≤ 71*W/13 := min_le_left _ _
  have ft := (Nat.le_div_iff_mul_le (by decide : 0 < 13)).mp nt
  rw [Nat.mul_comm] at ft
  exact bd.trans (price W _ _ lo (min_le_left (2^43*W+cap) (2^81)) top ft (min_le_right _ _))

end
end FormalProof4FHE.HasteBoots.WhirMultiDiscount
