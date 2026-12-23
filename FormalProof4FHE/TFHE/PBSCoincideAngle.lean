module
public import FormalProof4FHE.TFHE.PBSCoincidePeriod
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
variable (p q : Trial) (R : RingTape) (he : identical p q R stock.n)
include he

theorem live (n : ℕ) (hn : n ≤ stock.n) : p.started n ↔ q.started n := by
  induction n with
  | zero => simp [Trial.started]
  | succ n ih =>
    let i : RoundIdx := ⟨n,hn⟩
    rw [p.started_next i R,q.started_next i R,show i.val = n from rfl,ih (by omega)]
    have hd : ∀ z, digits p.addr i (p.state R n) z = digits q.addr i (q.state R n) z :=
      he i hn
    simp only [Live,hd]

theorem after (hk : p.addr.key = q.addr.key) (h : ¬periodic p R) (i : RoundIdx)
    (hs : p.started i.val) (hb : |angle p.addr i - angle q.addr i| ≤ 2048) :
    (angle p.addr i - angle q.addr i) % 2048 = 0 := by
  by_contra hn
  rw [abs_le] at hb
  let m : Fin 4097 := ⟨(angle p.addr i - angle q.addr i + 2048).toNat,by omega⟩
  have hm : Five.offset m = angle p.addr i - angle q.addr i := by
    simp only [Five.offset,m]
    omega
  apply h
  refine ⟨m,by rw [hm];exact hn,?_⟩
  rw [hm]
  apply Fiber.last_live p _ R i.val i.isLt.le hs
  have hdiff (j : Index) : small 22000 ((p.state R i.val false + -(q.state R i.val false)) j) := by
    have hi : i.val < 630 := i.isLt
    rw [← sub_eq_add_neg]
    exact (diff_small p q R hk i.val i.isLt.le (fun k hl => he k (hl.trans i.isLt)) j).of_eq
      (Int.ModEq.refl _) (by omega)
  intro j
  exact gap_small _ _ _ _ hdiff (equal_diff p q i _ _ (he i i.isLt)) j

theorem angle_eq (hk : p.addr.key = q.addr.key) (h : ¬periodic p R)
    (hc : cell p = cell q) (hl : p.lut = positive) (hl' : q.lut = positive)
    (i : RoundIdx) (hb : |angle p.addr i - angle q.addr i| ≤ 2048) :
    (angle p.addr i - angle q.addr i) % 2048 = 0 := by
  by_cases hs : p.started i.val
  · exact after p q R he hk h i hs hb
  have ht := start_eq p q (hl.trans hl'.symm) hc
  have hd := he i i.isLt
  rw [p.before R _ i.isLt.le hs,q.before R _ i.isLt.le
    (mt (live p q R he _ i.isLt.le).mpr hs),← ht,hl] at hd
  exact original p q i hd
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
