module
public import FormalProof4FHE.TFHE.PBSRotorCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rotor
open Double Triple.Dormant Transcript
open scoped Classical
open ShuffleSum (preimage disp fibres)
open Letters (Alphabet)

variable {r : ℕ} (W : Fin r → C)

def stripe (r t : ℕ) (a : C) (i : Fin (r+t)) := if i.val < t then a else (1:C)

theorem start {r : ℕ} (hr : r ≤ 15) : table (fun _ : Fin r => 1) (base r) := by
  induction r with
  | zero => exact zero
  | succ j ih =>
    have h := next _ (ih (by omega)) 1 (initial ⟨j,hr⟩)
    have he : Fin.cons (1:C) (fun _ : Fin j => (1:C)) = (fun _ : Fin (j+1) => (1:C)) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he] at h
    exact h

theorem layer {t : ℕ} (hr : r ≤ 15) (a : C)
    (h : ∀ j : Fin t, agrees (run a (base r) j) (run a (base r) (j.val+1)) a) :
    table (stripe r t a) (run a (base r) t) := by
  induction t with
  | zero =>
    have he : stripe r 0 a = fun _ => 1 := by ext; simp [stripe]
    rw [he]
    exact start hr
  | succ j ih =>
    have he : stripe r (j+1) a = Fin.cons a (stripe r j a) := by
      funext i
      cases i using Fin.cases <;> simp [stripe]
    rw [he]
    exact next _ (ih (fun i => h i.castSucc)) a (h (Fin.last j))

theorem from_check {N t : ℕ} (hr : r ≤ 15) (a : C) (h : checker N r t a) :
    fibres (mark ∘ stripe r t a) N := by
  rintro ⟨x,y⟩
  exact (layer hr a h.1 x y).trans_le (h.2 x y)
end Circuit.Rotor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
