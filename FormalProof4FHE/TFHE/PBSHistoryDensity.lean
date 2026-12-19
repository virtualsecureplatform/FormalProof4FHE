module
public import FormalProof4FHE.TFHE.PBSHistoryRenew
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Density

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Compare the mass at one observable, keeping the selection inside the event. -/
def light (P : A → Prop) (f : A → B) (g : C → B) (k : ℝ) (b : B) :=
  (𝔼 x, flag (P x ∧ f x = b)) ≤ k * 𝔼 z, flag (g z = b)

private theorem partition (P : A → Prop) (f : A → B) (Q : B → Prop) :
    (𝔼 x, flag (P x ∧ Q (f x))) =
      ∑ b, 𝔼 x, flag (P x ∧ f x = b ∧ Q b) := by
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro b _ hb
    exact flag_false fun h => hb h.2.1.symm
  simp

theorem density (P : A → Prop) (f : A → B) (g : C → B) {k : ℝ} (hk : 0 ≤ k)
    (H : A → Prop) (Q : B → Prop)
    (h : ∀ x, H x → P x ∧ light P f g k (f x) ∧ Q (f x)) :
    (𝔼 x, flag (H x)) ≤ k * 𝔼 z, flag (Q (g z)) := by
  have he := partition (fun _ : C => True) g Q
  simp only [true_and] at he
  rw [he,Finset.mul_sum]
  refine le_trans (b := 𝔼 x, flag ((P x ∧ light P f g k (f x)) ∧ Q (f x))) ?_ ?_
  · apply Finset.expect_le_expect
    intro x _
    exact Dormant.monoFlag (fun hx => ⟨⟨(h x hx).1,(h x hx).2.1⟩,(h x hx).2.2⟩)
  rw [partition _ f Q]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : light P f g k b ∧ Q b
  · simp only [hb.2,and_true]
    refine le_trans ?_ hb.1
    apply Finset.expect_le_expect
    exact fun _ _ => Dormant.monoFlag fun h => ⟨h.1.1,h.2⟩
  have hz (x : A) : ¬ ((P x ∧ light P f g k (f x)) ∧ f x = b ∧ Q b) :=
    fun u => hb ⟨u.2.1 ▸ u.1.2,u.2.2⟩
  simp only [flag_false (hz _)]
  rw [Finset.expect_const_zero]
  exact mul_nonneg hk (Finset.expect_nonneg fun _ _ => flag_nonneg _)
theorem scale_compare {A B C : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSpace C]
    [MeasurableSingletonClass A] [MeasurableSingletonClass C] [Countable C]
    (μ : Measure C) [IsProbabilityMeasure μ] (f : A × C → Prop) (g : B × C → Prop)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, (𝔼 a, flag (f (a,y))) ≤ c * 𝔼 a, flag (g (a,y))) :
    ((uniform A).prod μ).real (Set.ofPred f) ≤ c * ((uniform B).prod μ).real (Set.ofPred g) := by
  rw [measureReal_def,measureReal_def,Measure.prod_apply_symm ((Set.to_countable _).measurableSet),
    Measure.prod_apply_symm ((Set.to_countable _).measurableSet),
    ← ENNReal.toReal_ofReal hc,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · rw [← Measure.prod_apply_symm ((Set.to_countable _).measurableSet)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]
  exact (uniform_mean (fun a => f (a,y))).le.trans
    ((h y).trans (mul_le_mul_of_nonneg_left (uniform_mean (fun a => g (a,y))).symm.le hc))

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool) (reuse : Bool)
local notation "S" => withRing s R
local notation "B₂" => second reuse a b

def root (W : SwitchMasks) : Tree → Vector
  | .leaf _ => 0
  | .gate l y => observed S t r l y W

def project : Tree → Vector → Vector
  | .leaf _, _ => 0
  | .gate _ _, v => v

def pairMap (p : Vector × Vector) :=
  (project a p.1, if reuse then 0 else project b p.2)

def roots (W : SwitchMasks) :=
  (root s t R r W a,if reuse then 0 else root s t R r W b)

theorem realize (W : SwitchMasks) (c : Tree) :
    ∃ j, run S t r W c = candidate s t R r c (root s t R r W c) j := by
  cases c with
  | leaf => exact ⟨0,rfl⟩
  | gate l y => exact reproduce s t R r l y W

theorem actual (W : SwitchMasks) :
    ∃ z, query S t r a B₂ W =
      possibilities s t R r a b reuse (roots s t R r a b reuse W) z := by
  obtain ⟨x,hx⟩ := realize s t R r W a
  obtain ⟨y,hy⟩ := realize s t R r W b
  refine ⟨(x,y),?_⟩
  cases reuse <;> simp only [query,second,possibilities,roots,combine,
    Bool.false_eq_true,ite_true,ite_false,hx,hy]

theorem unchanged (p : Vector × Vector) (z : PairIndex) :
    possibilities s t R r a b reuse (pairMap a b reuse p) z =
      possibilities s t R r a b reuse p z := by
  have he (c : Tree) (v : Vector) (k : Fin 2048) :
      candidate s t R r c (project c v) k = candidate s t R r c v k := by
    cases c <;> rfl
  cases reuse <;> simp only [possibilities,combine,pairMap,ite_true,Bool.false_eq_true,ite_false,he]

/-- A single rotation index covers repeated wires and gates with a primary operand. -/
def single : Tree → Tree → Bool → Bool
  | _, _, true => true
  | .leaf _, _, _ => true
  | _, .leaf _, _ => true
  | _, _, _ => false

def factor : ℝ := if single a b reuse then 2048 else 1

theorem factor_pos : 0 < factor a b reuse := by unfold factor; split <;> norm_num

theorem diagonal (hs : single a b reuse = true) (p : Vector × Vector) (z : PairIndex) :
    ∃ k : Fin 2048, possibilities s t R r a b reuse p z =
      possibilities s t R r a b reuse p (k,k) := by
  cases reuse
  · cases a with
    | leaf => exact ⟨z.2,by simp only [possibilities,candidate]⟩
    | gate =>
      cases b with
      | leaf => exact ⟨z.1,by simp only [possibilities,candidate]⟩
      | gate => cases hs
  exact ⟨z.1,by simp only [possibilities,combine,ite_true]⟩

def leftOver (W : SwitchMasks) := ¬ tested s t R r a b i j W reuse ∧ misses s t R r a B₂ i j W

def leftKS (W : SwitchMasks) :=
  leftOver s t R r a b i j reuse W ∧ ¬ inWindow s t R r a B₂ i j W

def leftMid (W : SwitchMasks) :=
  leftKS s t R r a b i j reuse W ∧ mid s (observed S t r a B₂ W)

def parentPass (W : SwitchMasks) :=
  let m := observed S t r a B₂
  leftOver s t R r a b i j reuse W ∧
    light (leftOver s t R r a b i j reuse) m id 2 (m W)

/-- Three separate counts. No joint independence of parent and child masks is required. -/
def admits (W : SwitchMasks) :=
  let m := observed S t r a B₂
  let f := roots s t R r a b reuse
  let g := pairMap a b reuse
  leftOver s t R r a b i j reuse W ∧
    light (leftOver s t R r a b i j reuse) m id 2 (m W) ∧
    (inWindow s t R r a B₂ i j W ∨
      (light (leftKS s t R r a b i j reuse) f g (2 * factor a b reuse) (f W) ∧
       (¬ mid s (m W) ∨ light (leftMid s t R r a b i j reuse) f g (2/2^18 * factor a b reuse) (f W))))

theorem parent_of_admits (W : SwitchMasks) (h : admits s t R r a b i j reuse W) :
    parentPass s t R r a b i j reuse W := ⟨h.1,h.2.1⟩

theorem parent (P : SwitchMasks → Prop) (Q : Vector → Prop)
    (h : ∀ W, P W → Q (observed S t r a B₂ W)) :
    (𝔼 W, flag (parentPass s t R r a b i j reuse W ∧ P W)) ≤ 2 * 𝔼 v, flag (Q v) := by
  refine density (leftOver s t R r a b i j reuse) (observed S t r a B₂) id
    (by norm_num : (0:ℝ) ≤ 2) _ Q ?_
  exact fun W u => ⟨u.1.1,u.1.2,h W u.2⟩

theorem pair (P : SwitchMasks → Prop) (q : ℚ) (k : ℝ) (hk : 0 ≤ k)
    (H : SwitchMasks → Prop)
    (h : ∀ W, H W → P W ∧ light P (roots s t R r a b reuse) (pairMap a b reuse)
      k (roots s t R r a b reuse W) ∧ exceeds s (query S t r a B₂ W) q r) :
    (𝔼 W, flag (H W)) ≤ k * 𝔼 p, flag (∃ z, exceeds s (possibilities s t R r a b reuse p z) q r) := by
  let Q := fun p => ∃ z, exceeds s (possibilities s t R r a b reuse p z) q r
  have ht := density P (roots s t R r a b reuse) (pairMap a b reuse) hk H Q
  simp only [Q,unchanged] at ht
  apply ht
  intro W hw
  obtain ⟨hp,hl,he⟩ := h W hw
  obtain ⟨z,hz⟩ := actual s t R r a b reuse W
  rw [hz] at he
  exact ⟨hp,hl,z,he⟩
end Density
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
