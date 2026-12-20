module
public import FormalProof4FHE.TFHE.PBSAngleCountPrefix
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
/-- Only the common input state at this row is needed. Previous
decompositions and the histories producing it can be different. -/
theorem rigid (p q : Trial) (R : RingTape) (k : RoundIdx)
    (hl : p.lut = positive) (h : ¬Coincide.periodic p R)
    (hd : equalDigits p q k (p.state R k.val) (p.state R k.val))
    (hb : |angle p.addr k - angle q.addr k| ≤ 2048) :
    (angle p.addr k - angle q.addr k) % 2048 = 0 := by
  by_cases hs : p.started k.val
  · by_contra hn
    rw [abs_le] at hb
    let m : Fin 4097 := ⟨(angle p.addr k - angle q.addr k + 2048).toNat,by omega⟩
    have hm : Five.offset m = angle p.addr k - angle q.addr k := by
      simp only [Five.offset,m]
      omega
    apply h
    refine ⟨m,by rw [hm];exact hn,?_⟩
    rw [hm]
    apply Fiber.last_live p _ R k.val k.isLt.le hs
    apply gap_small _ _ _ _ _ (equal_diff p q k _ _ hd)
    intro j
    rw [add_neg_cancel,Pi.zero_apply]
    exact ⟨0,by decide,Int.ModEq.refl _⟩
  rw [p.before R _ k.isLt.le hs,hl] at hd
  exact Coincide.original p q k hd

variable (s : Setup stock) (t : Twiddles) (r : RowWords)
    (i : Fin 2048) (q : Trial) (R : RingTape) (k : RoundIdx) (u : Vector)
local notation "p" => (fun v => refTrial s t r v i)
local notation "P" => (p u)

def matchAt :=
  equalDigits P q k ((P).state R k.val) (q.state R k.val) ∧ ¬Coincide.periodic P R

theorem same_angle (v : Vector) (ha : ∀ a : RoundIdx, a.val < k.val → u a = v a)
    (hu : matchAt s t r i q R k u) (hv : matchAt s t r i q R k v) :
    (nearest (u k).val 5 - nearest (v k).val 5) % 2048 = 0 := by
  have hd : equalDigits P (p v) k ((P).state R k.val) ((P).state R k.val) := by
    have he := hv.1
    rw [← past s t r i R u v _ k.isLt.le ha] at he
    exact fun z => (hu.1 z).trans (he z).symm
  have hh := rigid _ _ _ _ rfl hu.2 hd
  rw [angle,angle,show (P).addr.mask = lift u from pilot_mask s u i _,
    show (p v).addr.mask = lift v from pilot_mask s v i _] at hh
  refine hh ?_
  change |nearest (u k).val 5 - nearest (v k).val 5| ≤ 2048
  have h₁ := (u k).isLt
  have h₂ := (v k).isLt
  norm_num [nearest,halfStep,abs_le]
  omega

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
