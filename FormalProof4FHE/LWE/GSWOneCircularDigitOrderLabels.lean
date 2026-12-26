import FormalProof4FHE.LWE.GSWOneCircularDigitOrderComparisons

/-! # Comparison trees with a shared finite label -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.DigitOrder

open Security GSWSelfKey Prediction GSWSampling GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open DigitSlice (Noises Observers Secure)

/-! ## From comparisons to Walsh coefficients on one GSW digit -/

section

open IntervalBits (out)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open DigitSlice (maskAt)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Replies" => Bits (dimension k) → Correction.Affine.Body k
local notation "Tab" => Correction.Affine.Body k → Bits (dimension k) → ℝ

theorem rescale {G : Tab} {L M : ℝ} (hl : 0 < L) (h : Bounds G L M) :
    DigitMean.Factors k G (M*L) := by
  obtain ⟨I,inst,u,v,e,hu,hv⟩ := h
  have hp : 0 < Real.sqrt L := Real.sqrt_pos.mpr hl
  refine ⟨I,inst,fun z i ↦ u z i / Real.sqrt L,fun x i ↦ v x i * Real.sqrt L,?_,?_,?_⟩
  · intro z x
    rw [e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp
    field_simp
  · intro z
    simp only [div_pow,← Finset.sum_div,Real.sq_sqrt hl.le]
    exact (div_le_one hl).mpr (hu z)
  refine Finset.expect_le Finset.univ_nonempty (fun x _ ↦ ?_)
  simp only [mul_pow,← Finset.sum_mul,Real.sq_sqrt hl.le]
  exact mul_le_mul_of_nonneg_right (hv x) hl.le

/-- Logarithmic cost per real comparison in the column estimate. -/
def charge (t : ℕ) := 2 * (logWidth (N*2+4) * t)

theorem order_bits : (N:ℝ)*2+5 ≤ (2:ℝ)^logWidth (N*2+4) := by
  have h : N*2+4+1 < 2^logWidth (N*2+4) := Nat.lt_pow_succ_log_self (by decide) _
  have ht : N*2+5 ≤ 2^logWidth (N*2+4) := by omega
  exact_mod_cast ht

theorem factors {G : Tab} {t : ℕ} (h : Tree (Body) (Ks) t G) :
    DigitMean.Factors k G ((2:ℝ)^charge k t) := by
  have hc : Fintype.card (Ks) ≤ 2^N := by simp [Bits]
  have hh := h.paired hc
  have hu : ((N:ℝ)*2+5)^t ≤ (2:ℝ)^(logWidth (N*2+4)*t) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (order_bits k) _
  rw [charge,mul_comm,pow_mul]
  rw [sq]
  exact rescale k (by positivity) (hh.mono hu)

theorem energy {G : Tab} {t : ℕ} (h : Tree (Body) (Ks) t G) (y : Replies) :
    NativeDiagonal.energy (fun s ↦ G (y s)) ≤ (2:ℝ)^charge k t :=
  DigitMean.factor_energy k G (factors k h) y

end

/-! ## Charging a disclosed label once -/

section

variable {Z X Y V : Type} {G H : Z → X → ℝ} {L M : ℝ}
theorem Bounds.swap (h : Bounds G L M) : Bounds (fun x z ↦ G z x) M L := by
  obtain ⟨I,inst,u,v,e,hu,hv⟩ := h
  refine ⟨I,inst,v,u,fun x z ↦ ?_,hv,hu⟩
  exact (e z x).trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

variable {I : Type} [Fintype I]

theorem left_label (a : Z → I) (F : I → Z → X → ℝ) (h : ∀ i, Bounds (F i) L M) :
    Bounds (fun z x ↦ F (a z) z x) L (Fintype.card I * M) := by
  unfold Bounds at h
  choose J inst u v e hu hv using h
  let _ : ∀ i, Fintype (J i) := inst
  refine ⟨Σ i, J i,inferInstance,fun z t ↦ if t.1 = a z then u t.1 z t.2 else 0,
    fun x t ↦ v t.1 x t.2,?_,?_,?_⟩
  · intro z x
    simp [Fintype.sum_sigma,ite_mul,e]
  · intro z
    simpa [Fintype.sum_sigma,ite_pow] using hu (a z) z
  intro x
  simp only [Fintype.sum_sigma]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hv i x).trans (by simp)

theorem right_label (a : X → I) (F : I → Z → X → ℝ) (h : ∀ i, Bounds (F i) L M) :
    Bounds (fun z x ↦ F (a x) z x) (Fintype.card I * L) M := by
  have ha : ∀ i, Bounds (fun x z ↦ F i z x) M L :=
    fun i ↦ Bounds.swap (G := F i) (L := L) (M := M) (h i)
  exact (left_label a (fun i x z ↦ F i z x) ha).swap

end

/-! ## A common budget for comparisons and one initial disclosure -/

section

open IntervalBits (out)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open DigitSlice (maskAt)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Replies" => Bits (dimension k) → Correction.Affine.Body k
local notation "Tab" => Correction.Affine.Body k → Bits (dimension k) → ℝ

def Certified (G : Tab) (b : ℕ) :=
  ∃ L M : ℝ, 0 < L ∧ M*L ≤ (2:ℝ)^b ∧ Bounds G L M

theorem certified {G : Tab} {b : ℕ} (h : Certified k G b) (y : Replies) :
    NativeDiagonal.energy (fun s ↦ G (y s)) ≤ (2:ℝ)^b := by
  obtain ⟨L,M,hl,hc,hg⟩ := h
  exact (DigitMean.factor_energy k G (rescale k hl hg) y).trans hc

noncomputable def normCost (t : ℕ) := ((N:ℝ)*2+5)^t

theorem norm_pos (t : ℕ) : 0 < normCost k t := by unfold normCost; positivity

theorem norm_le (t : ℕ) : (normCost k t)^2 ≤ (2:ℝ)^charge k t := by
  rw [charge,mul_comm,pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (order_bits k) t) _

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J] {t a b : ℕ}

theorem labels (u : (Body) → I) (v : (Ks) → J) (F : I → J → Tab)
    (hc : Fintype.card I * Fintype.card J ≤ 2^a) (he : a + charge k t ≤ b)
    (h : ∀ i j, Tree (Body) (Ks) t (F i j)) :
    Certified k (fun z x ↦ F (u z) (v x) z x) b := by
  let L := normCost k t
  have hl : 0 < L := norm_pos k t
  have hu (i : I) : Bounds (fun z x ↦ F i (v x) z x) (Fintype.card J * L) L :=
    right_label v (F i) (fun j ↦ (h i j).paired
      (show Fintype.card (Ks) ≤ 2^N by simp [Bits]))
  refine ⟨_,_,?_,?_,left_label u (fun i z x ↦ F i (v x) z x) hu⟩
  · exact mul_pos (by positivity) hl
  rw [mul_mul_mul_comm,← sq]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)
  rw [pow_add]
  exact mul_le_mul (by exact_mod_cast hc) (norm_le k t) (sq_nonneg _) (by positivity)

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitOrder
