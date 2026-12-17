import FormalProof4FHE.LWE.GSWOneCircularMaskTransportLayerQuad

/-! # Local checks for fixed gadget coefficients on the full stored view -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer
open Restriction Prediction GSWSelfKey GSWSampling Tangent Tangent.Clique Extrapolate

variable {n q d : ℕ} [NeZero q]
  (g : GSWGadget.Parameters q) (p : ℕ) (e : Block.Pool.LayoutAt d n)
  (R rounds : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "W" => Outside g p d n
local notation "η" => UniformInterval.sample q R rounds
local notation "A₀" => Masks q d (errorCount g n p)

def supportSet (a : Bits d) := Finset.univ.filter fun i ↦ a i = true

def ticket (a : Bits d) : Fin (d+1) :=
  ⟨(supportSet a).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (supportSet a))⟩

def anchor (w : Fin (d+1)) :=
  Finset.univ.map (Fin.castLEEmb (Nat.le_of_lt_succ w.isLt))

theorem card_anchor (w : Fin (d+1)) : (anchor w).card = w.val := by simp [anchor]

def budget (d L : ℕ) := L + d * (2 * L + d * (4 * L))

def phaseError (z : W) (H : Update q d M) (A : A₀) (j : Fin M) (S : Finset (Fin d)) :=
  H.signal (bits S) 0 A j - Direct.signal g p (join e Bool (bits S,z.1)) ∅ j

def Pass (z : W) (H : Update q d M) (w : Fin (d+1)) (L : ℕ) (A : A₀) :=
  ∀ j, Local (phaseError g p e z H A j) (anchor w) L

def DegreeTwo {m : ℕ} (H : Update q d m) :=
  ∀ (A : Masks q d m) j, Quadratic (fun S ↦ H.signal (bits S) 0 A j)

theorem degree_copies {m : ℕ} (C : Copies q d m) : DegreeTwo C.update := copies C

theorem sound (z : W) (H : Update q d M) (a : Bits d) (L : ℕ) (A : A₀)
    (h : DegreeTwo H) (hp : Pass g p e z H (ticket a) L A) (j : Fin M) :
    magnitude ((H.signal a 0 A - Direct.signal g p (join e Bool (a,z.1)) ∅) j) ≤
      budget d L := by
  have hc : (supportSet a).card = (anchor (ticket a)).card := by rw [card_anchor]; rfl
  have ha : bits (supportSet a) = a := by funext i; simp [bits, supportSet]
  have ht := interpolate _ _ L ((h A j).sub (target g p e z.1 j)) (hp j) _ hc
  rw [ha] at ht
  exact ht

noncomputable def failure (z : W) (H : Update q d M) (w : Fin (d+1)) (L : ℕ) :=
  Pr[fun A ↦ ¬Pass g p e z H w L A | ($ᵗ A₀)].toReal

def atMask (A : A₀) (y : Fin M → ZMod q) : ProbComp (Raw g p d n) := do
  let f ← ProbComp.sampleIID M η
  return (A, y + f)

theorem close (A : A₀) (x y : Fin M → ZMod q) (L : ℕ)
    (h : ∀ j, magnitude ((x-y) j) ≤ L) :
    tvDist (atMask g p R rounds A x) (atMask g p R rounds A y) ≤
      Reduction.loss M R rounds L := by
  have hd := (tvDist_map_le (fun f : Fin M → ZMod q ↦ (A, y + f)) _ _).trans
    (FiniteProduct.tvDist_add_fin_mOfFn_le_sum M η (x-y))
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hd
  conv_lhs => arg 1; rw [show x = y + (x-y) by abel]
  simp only [atMask, add_assoc y]
  refine hd.trans ?_
  unfold Reduction.loss
  refine le_trans (b := ∑ _ : Fin M, ((L : ℝ) / (2 * R + 1) + 2 * (1 / 2 : ℝ) ^ rounds))
    ?_ (by simp [mul_add])
  refine Finset.sum_le_sum fun i _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hb := h i
  unfold magnitude at hb
  gcongr

theorem conditional (z : W) (H : Update q d M) (a : Bits d) (L : ℕ) (h : DegreeTwo H) :
    |gain g p η D e z a (Transport.target g p e z a) -
      Flood.changeOfScore g p R rounds D e z a H| ≤
      Reduction.loss M R rounds (budget d L) + failure g p e z H (ticket a) L := by
  classical
  let Y := fun A : A₀ ↦ vecMul (binaryEmbed a) A + Direct.signal g p (join e Bool (a,z.1)) ∅
  let T := fun A ↦ atMask g p R rounds A (Y A)
  let V := fun A : A₀ ↦ atMask g p R rounds A (vecMul (binaryEmbed a) A + H.signal a 0 A)
  let patch := fun A ↦ if Pass g p e z H (ticket a) L A then T A else V A
  have hd : tvDist (($ᵗ A₀) >>= V) (($ᵗ A₀) >>= T) ≤
      Reduction.loss M R rounds (budget d L) + failure g p e z H (ticket a) L := by
    refine (tvDist_triangle _ (($ᵗ A₀) >>= patch) _).trans (add_le_add ?_ ?_)
    · apply tvDist_bind_left_le_const'
      intro A
      unfold patch
      split
      · apply close
        unfold Y
        rw [add_sub_add_left_eq_sub]
        exact sound g p e z H a L A h ‹_›
      · rw [tvDist_self]
        unfold Reduction.loss
        positivity
    · unfold failure
      apply tvDist_bind_left_event_le
      intro A ha
      simp [patch, not_not.mp ha]
  rw [gain, Flood.changeOfScore, sub_sub_sub_cancel_right, abs_sub_comm]
  have hh := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le (observe g p D e z) _ _).trans hd)
  simp only [score, move, Function.comp_def, Transport.target, Equiv.coe_addRight,
    Twin.fixed, Update.clean, V, T, atMask, Y, bind_assoc, pure_bind, Prod.mk_add_mk, add_zero,
    add_right_comm (vecMul (binaryEmbed a) _)] at hh ⊢
  exact hh

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer
