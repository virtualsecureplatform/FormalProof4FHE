module
public import FormalProof4FHE.TFHE.PBSFourSpan
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Four
open Double
open Triple.Dormant

variable (k : Secret) (bits : Fin 1 → Bool) (e : Fin 1 → Word)

theorem via_bound (y z w : Cipher) (b c : ZMod 2) :
    (𝔼 m, flag (viaInput (firstQuery k bits e m) y z w b c)) ≤ 1/2^80 := by
  by_cases h : ∃ m, viaInput (firstQuery k bits e m) y z w b c
  · obtain ⟨a,ha⟩ := h
    refine le_trans ?_ (linked_bound k bits e y (firstQuery k bits e a) 0)
    apply Finset.expect_le_expect
    intro m _
    apply monoFlag
    intro hm i
    have he := add_right_cancel (add_right_cancel ((ha i).symm.trans (hm i)))
    rw [zero_mul,add_zero]
    exact he
  simp only [flag_false (not_exists.mp h _),Fintype.expect_const]
  norm_num

variable (t : Twiddles) (r : RowWords) (u v w : Vector) (R : RingTape)

local notation "s" => secret k
local notation "A" => (fun i => Double.result s t r u i R)
local notation "B" => (fun i => Double.result s t r v i R)
local notation "C" => (fun i => Double.result s t r w i R)

def possible4 (m : MasksIn 1) :=
  ∃ i j l, depends (firstQuery k bits e m) (A i) (B j) (C l)

def fromInput (m : MasksIn 1) :=
  ∃ i j l b c, viaInput (firstQuery k bits e m) (A i) (B j) (C l) b c

theorem from_input_bound :
    (𝔼 m, flag (fromInput k bits e t r u v w R m)) ≤ 1/2^45 := by
  have h (i j l b) := sum_bound
    (fun c m => viaInput (firstQuery k bits e m) (A i) (B j) (C l) b c)
    (fun c => via_bound k bits e _ _ _ b c)
  have g (i j l) := sum_bound
    (fun b m => ∃ c, viaInput (firstQuery k bits e m) (A i) (B j) (C l) b c) (h i j l)
  have f (i j) := sum_bound
    (fun l m => ∃ b c, viaInput (firstQuery k bits e m) (A i) (B j) (C l) b c) (g i j)
  have p (i) := sum_bound
    (fun j m => ∃ l b c, viaInput (firstQuery k bits e m) (A i) (B j) (C l) b c) (f i)
  refine (sum_bound (fun i m => ∃ j l b c,
    viaInput (firstQuery k bits e m) (A i) (B j) (C l) b c) p).trans ?_
  rw [Fintype.card_fin,ZMod.card]
  norm_num

theorem relation_average :
    (𝔼 m, flag (possible4 k bits e t r u v w R m)) ≤
    flag (anySparse s t r u R) + flag (anySparse s t r v R) + flag (anySparse s t r w R) +
    flag (anyPair s t r u w R) + flag (anyPair s t r v w R) + 1/2^45 := by
  refine le_trans ?_ (add_le_add_right (from_input_bound k bits e t r u v w R) _)
  rw [← Fintype.expect_const (ι := MasksIn 1) (a := _ + flag (anyPair s t r v w R)),
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro m _
  have hf (a : Prop) : 0 ≤ flag a := flag_nonneg _
  by_cases h : possible4 k bits e t r u v w R m
  · rw [flag_true h]
    obtain ⟨i,j,l,h⟩ := h
    have ha := hf (anySparse s t r u R)
    have hb := hf (anySparse s t r v R)
    have hc := hf (anySparse s t r w R)
    have hd := hf (anyPair s t r u w R)
    have he := hf (anyPair s t r v w R)
    have hg := hf (fromInput k bits e t r u v w R m)
    rcases h with h|h|h|h|h|h
    · linarith only [hb,hc,hd,he,hg,flag_true (show anySparse s t r u R from ⟨i,h⟩)]
    · linarith only [ha,hc,hd,he,hg,flag_true (show anySparse s t r v R from ⟨j,h⟩)]
    · linarith only [ha,hb,hd,he,hg,flag_true (show anySparse s t r w R from ⟨l,h⟩)]
    · linarith only [ha,hb,hc,he,hg,flag_true (show anyPair s t r u w R from ⟨i,l,h⟩)]
    · linarith only [ha,hb,hc,hd,hg,flag_true (show anyPair s t r v w R from ⟨j,l,h⟩)]
    · linarith only [ha,hb,hc,hd,he,flag_true
        (show fromInput k bits e t r u v w R m from ⟨i,j,l,h⟩)]
  rw [flag_false h]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hf _) (hf _))
    (hf _)) (hf _)) (hf _)) (hf _)

theorem reference_bound :
    (𝔼 w, 𝔼 v, 𝔼 u, 𝔼 R, 𝔼 m, flag (possible4 k bits e t r u v w R m)) ≤ 11/2^47 := by
  refine le_trans (Finset.expect_le_expect fun w _ => Finset.expect_le_expect fun v _ =>
    Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ =>
      relation_average k bits e t r u v w R) ?_
  simp only [Finset.expect_add_distrib,Fintype.expect_const]
  have h := sparse_cells s t r
  have g := pair_cells s t r
  linarith

end Circuit.Four
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
