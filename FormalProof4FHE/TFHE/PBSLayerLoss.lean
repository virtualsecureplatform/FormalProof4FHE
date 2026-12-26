module
public import FormalProof4FHE.TFHE.PBSLayerPair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

variable {α : Type} [Fintype α]
theorem two {P Q : α → Prop} {a b : ℝ} (h : (𝔼 x, flag (P x)) ≤ a)
    (k : (𝔼 x, flag (Q x)) ≤ b) :
    (𝔼 x, flag (P x ∨ Q x)) ≤ a+b := by
  have ht := add_le_add h k
  rw [← Finset.expect_add_distrib] at ht
  exact (Finset.expect_le_expect fun _ _ => flag_union id).trans ht

theorem cancel_probe (x : Suffix → ZMod 2) : x + x = 0 := by
  funext i
  exact (by decide : ∀ a : ZMod 2, a+a=0) (x i)

def firstLoss (x y : Cipher) := probe x = 0 ∨ probe y = 0 ∨ probe x + probe y = 0

def mixedLoss (x y : Cipher) := probe y = 0 ∨ probe x + probe y = 0

def pairLoss (x y z : Cipher) :=
  ¬ active z ∨ probe x = probe z ∨ probe y = probe z ∨ probe x + probe y = probe z

theorem first_ready (x y : Cipher) (h : ¬ firstLoss x y) :
    active x ∧ Free ⟨[x,x],y⟩ := by
  have hx : active x := not_not.mp fun hn => h (.inl (probe_inactive x hn))
  have hy : active y := not_not.mp fun hn => h (.inr (.inl (probe_inactive y hn)))
  refine ⟨hx,not_not.mp fun hn => h (.inr (.inr ?_))⟩
  rw [probe_match x y (matching _ _ hy hn),cancel_probe]

theorem mixed_ready (x y : Cipher) (h : ¬ mixedLoss x y) :
    Free ⟨[x,x],y⟩ := by
  have hy : active y := not_not.mp fun hn => h (.inl (probe_inactive y hn))
  refine not_not.mp fun hn => h (.inr ?_)
  rw [probe_match x y (matching _ _ hy hn),cancel_probe]

theorem pair_ready (x y z : Cipher) (h : ¬ firstLoss x y) (hf : ¬ Free ⟨[x,y],z⟩) :
    pairLoss x y z := by
  obtain ⟨hx,hy⟩ := first_ready x y h
  rcases alternatives x y z hx hy hf with hn|he|⟨b,hb⟩
  · exact .inl hn
  · right;right;left
    apply probe_match
    exact funext fun i => he i ⟨0,by decide⟩
  unfold linked at hb
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl|rfl
  · simp only [zero_mul,add_zero] at hb
    exact .inr (.inl (funext fun i => (hb i).symm))
  simp only [one_mul] at hb
  exact .inr (.inr (.inr (funext fun i => (hb i).symm)))

variable {n : ℕ} (s : Setup stock) (bits : Fin n → Bool) (e : Fin n → Word)
  (p q : Duo n)
local notation "X" => first s bits e p
local notation "Y" => first s bits e q

theorem first_loss_bound (h : ¬ same p q) :
    (𝔼 m, flag (firstLoss (X m) (Y m))) ≤ 3/2^80 := by
  refine (two (mobile_bound _ (mobile_base s bits e p) 0)
    (two (mobile_bound _ (mobile_base s bits e q) 0)
      (mobile_bound _ (mobile_pair s bits e p q h) 0))).trans ?_
  norm_num

theorem mixed_loss_bound (a : Fin n) (v : Cipher) :
    (𝔼 m, flag (mixedLoss (X m) (mixed s bits e a v m))) ≤ 2/2^80 := by
  refine (two (mobile_bound _ (mobile_mixed s bits e a v) 0)
    (mobile_bound _ (mixed_base s bits e a v p) 0)).trans ?_
  norm_num

theorem pair_loss_bound (h : ¬ same p q) (z : Cipher) :
    (𝔼 m, flag (pairLoss (X m) (Y m) z)) ≤ flag (¬ active z) + 3/2^80 := by
  have ha := mobile_bound _ (mobile_base s bits e p) (probe z)
  have hb := mobile_bound _ (mobile_base s bits e q) (probe z)
  have hc := mobile_bound _ (mobile_pair s bits e p q h) (probe z)
  have hd : (𝔼 _ : MasksIn n, flag (¬ active z)) ≤ flag (¬ active z) :=
    (Fintype.expect_const _).le
  refine (two hd (two ha (two hb hc))).trans ?_
  linarith

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
