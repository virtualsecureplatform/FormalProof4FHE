module
public import FormalProof4FHE.TFHE.PBSHistoryCapacity
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit

theorem small_phase {x : ℤ} (h : |(x:ℝ)/2^32| < 2/42) :
    -(2^28:ℤ) < x ∧ x < 2^28 := by
  have he : -(2^28:ℝ) < x ∧ (x:ℝ) < 2^28 := by
    obtain ⟨hl,hr⟩ := abs_lt.mp h
    constructor <;> linarith
  exact_mod_cast he

theorem truth_unique {x : ℤ} {a b c d : Bool}
    (h : Within x (Gate.nand.center a b) (2/42))
    (k : Within x (Gate.nand.center c d) (2/42)) :
    Gate.nand.truth a b = Gate.nand.truth c d := by
  obtain ⟨u,hu,hs⟩ := h
  obtain ⟨v,hv,ht⟩ := k
  have he := hu.symm.trans hv
  have h₁ := small_phase hs
  have h₂ := small_phase ht
  clear hu hv hs ht
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Gate.truth,Gate.center,Gate.form,encodeWord,Int.ModEq] at he ⊢ <;> omega

variable (s : Setup stock) (t : Twiddles) (bits : ℕ → Bool) (input : ℕ → Cipher)
  (w : Sample)

def request (os : List Op) (o : Op) :=
  Native.combine .nand (wires s t input os w o.1) (wires s t input os w o.2)

def prior : List Op → List Cipher
  | [] => []
  | o::os => request s t input w os o :: prior os

def responseAt (x : Cipher) :=
  let z := withRing s w.1
  extractCipher (Native.accumulator (t.library stock) (loaded z x w.2.1)
    (Native.phase z x) (keyErrors w.2.2) positive)

theorem response_eq (os : List Op) (o : Op) :
    wires s t input (o::os) w 0 = responseAt s t w (request s t input w os o) :=
  nand_eq (withRing s w.1) w.2.1 t w.2.2 (wires s t input os w o.1) (wires s t input os w o.2)

theorem request_ok (os : List Op) (o : Op) (h : ¬ fails s t bits input os w) :
    Within (Native.phase s (request s t input w os o))
      (Gate.nand.center (logic bits os o.1) (logic bits os o.2)) (2/42) := by
  have hv (i : ℕ) : ok s t bits input os w i := by
    by_contra hn
    exact h ⟨i,hn⟩
  have he := Native.gate_margin (d := 42) .nand (hv o.1) (hv o.2)
  rw [show Gate.nand.weight = 2 by rfl,Nat.cast_ofNat,Nat.cast_ofNat] at he
  exact he

theorem prior_ok (os : List Op) (h : ¬ fails s t bits input os w)
    (x : Cipher) (hx : x ∈ prior s t input w os) (a b : Bool)
    (hc : Within (Native.phase s x) (Gate.nand.center a b) (2/42)) :
    inside s (responseAt s t w x) (Gate.nand.truth a b) := by
  induction os with
  | nil => simp [prior] at hx
  | cons o os ih =>
    have hp : ¬ fails s t bits input os w := by
      rintro ⟨i,hi⟩
      exact h ⟨i+1,hi⟩
    rw [prior,List.mem_cons] at hx
    rcases hx with rfl|hx
    · rw [truth_unique hc (request_ok s t bits input w os o hp),← response_eq]
      by_contra hn
      exact h ⟨0,hn⟩
    exact ih hp hx

theorem novel (os : List Op) (o : Op) (h : ¬ fails s t bits input os w)
    (hf : localFail s t bits input os o w) :
    request s t input w os o ∉ prior s t input w os := by
  intro hx
  apply hf.2.2
  unfold ok
  rw [response_eq]
  exact prior_ok s t bits input w os h _ hx _ _ (request_ok s t bits input w os o h)

end Circuit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
