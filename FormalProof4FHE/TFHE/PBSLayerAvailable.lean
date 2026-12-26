module
public import FormalProof4FHE.TFHE.PBSLayerReference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

def lacking (s : Setup stock) (t : Twiddles) (a b : Tree) (reuse : Bool) (w : Sample) :=
  ¬ (allowed s t w.1 w.2.2 a b reuse w.2.1 ∧
    Free (record (withRing s w.1) t w.2.2 a (second reuse a b) w.2.1))

theorem mono_one (x y : Cipher) (h : Free ⟨[x,x],y⟩) : Free ⟨[x],y⟩ := by
  obtain ⟨d,hp,he⟩ := h
  refine ⟨d,?_,he⟩
  intro c hc
  exact hp c (List.mem_cons_of_mem x hc)

variable {n : ℕ} (s : Setup stock) (bits : Fin n → Bool) (e : Fin n → Word)
  (t : Twiddles) (r : RowWords) (p q : Duo n) (a : Fin n)

def branch (m : MasksIn n) :=
  Tree.gate (.leaf (leaf s bits e p.1 m)) (.leaf (leaf s bits e p.2 m))

local notation "A" => branch s bits e p
local notation "B" => branch s bits e q
local notation "X" => first s bits e p
local notation "Y" => first s bits e q

theorem both_available (h : ¬ same p q) :
    (𝔼 m, 𝔼 R, 𝔼 W, flag (lacking s t (A m) (B m) false (R,W,r))) ≤ 17/2^51 := by
  refine reference_cost _ (fun m => firstLoss (X m) (Y m)) (both s bits e t r p q)
    (first_loss_bound s bits e p q h) (both_bound s bits e t r p q h) ?_
  intro m hm R
  refine le_trans ?_ (joint_test s t R r (A m) (B m) false (pairLoss (X m) (Y m)))
  apply Finset.expect_le_expect
  intro W _
  apply monoFlag
  intro hn
  obtain ⟨hx,hy⟩ := first_ready _ _ hm
  have hh : allowed s t R r (A m) (B m) false W :=
    ⟨available _ hx,.inr (mono_one _ _ hy)⟩
  exact ⟨hh,pair_ready _ _ _ hm fun hf => hn ⟨hh,hf⟩⟩

theorem single_bound :
    (𝔼 m, flag (base s bits e p m = 0)) ≤ 3/2^80 :=
  (mobile_bound _ (mobile_base s bits e p) 0).trans (by norm_num)

theorem one_available :
    (𝔼 m, 𝔼 R, 𝔼 W, flag (lacking s t (.leaf (leaf s bits e a m)) (A m) false (R,W,r))) ≤
      17/2^51 := by
  refine reference_cost _ (fun m => base s bits e p m = 0) (one s bits e t r p a)
    (single_bound s bits e p) (one_bound s bits e t r p a) ?_
  intro m hm R
  let b := Tree.leaf (leaf s bits e a m)
  refine le_trans ?_ (joint_test s t R r b (A m) false (mixedLoss (X m)))
  apply Finset.expect_le_expect
  intro W _
  apply monoFlag
  intro hn
  have hx : active (X m) := not_not.mp fun h => hm (probe_inactive _ h)
  have hh : allowed s t R r b (A m) false W := ⟨trivial,.inr (available _ hx)⟩
  exact ⟨hh,not_not.mp fun h => hn ⟨hh,mono_one _ _ (mixed_ready _ _ h)⟩⟩

theorem repeated_available :
    (𝔼 m, 𝔼 R, 𝔼 W, flag (lacking s t (A m) (A m) true (R,W,r))) ≤ 17/2^51 := by
  refine reference_cost _ (fun m => base s bits e p m = 0) (repeated s bits e t r p)
    (single_bound s bits e p) (repeated_bound s bits e t r p) ?_
  intro m hm R
  refine le_trans ?_ (joint_test s t R r (A m) (A m) true
    (fun z => ¬ active z ∨ probe (X m) = probe z))
  apply Finset.expect_le_expect
  intro W _
  apply monoFlag
  intro hn
  have hx : active (X m) := not_not.mp fun h => hm (probe_inactive _ h)
  have hh : allowed s t R r (A m) (A m) true W := ⟨available _ hx,.inl rfl⟩
  refine ⟨hh,or_iff_not_imp_left.mpr fun hz => probe_match _ _
    (matching _ _ (not_not.mp hz) fun hf => hn ⟨hh,hf⟩)⟩

theorem direct_available :
    (𝔼 m, 𝔼 R, 𝔼 W, flag (lacking s t (.leaf (leaf s bits e p.1 m))
      (.leaf (leaf s bits e p.2 m)) false (R,W,r))) ≤ 17/2^51 := by
  refine le_trans ?_ ((single_bound s bits e p).trans (by norm_num : (3:ℝ)/2^80 ≤ 17/2^51))
  apply Finset.expect_le_expect
  intro m _
  apply Finset.expect_le Finset.univ_nonempty
  intro R _
  apply Finset.expect_le Finset.univ_nonempty
  intro W _
  apply monoFlag
  exact fun hn => probe_inactive (X m) (fun h => hn ⟨⟨trivial,.inr trivial⟩,available _ h⟩)

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
