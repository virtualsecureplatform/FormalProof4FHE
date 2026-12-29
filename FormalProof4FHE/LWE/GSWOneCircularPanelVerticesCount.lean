import FormalProof4FHE.LWE.GSWOneCircularPanelRecordsSecurity

/-! # Security from the number of disjoint samples -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PanelVertices
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open PrecisionBudget (span)
open FreeSet (amount)
open UniformCharge (eval)
open ExposedGroups (clear Records)
open CleanTrials (failures)
open UniformCharge (shift)
open PanelRecords (Few checkSet)
open StableVertices (Preserves)

/-! ## The complete incident record and the fraction of usable samples -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Rows" => Finset (Fin (dimension k))
local notation "sets" => PositiveSet.sets k
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k
local notation "Family" => ({A // A ∈ PositiveSet.sets k} → ViewObserver k)

def Count (r : ℕ) (V : Rows) :=
  (N).choose m ≤ r * (N-V.card).choose m

noncomputable def failures (r : ℕ) (B : Cover) :=
  𝔼 x, if Count k r (B x) then (0:ℝ) else 1

def ByCount (b r : ℕ) (ρ : ℝ) (F : offer) :=
  ∃ (B : Cover) (D : Dets), Records k D B ∧ (∀ i, Mixture wire (D i) b) ∧ Few k B ∧
    Preserves k B F ∧ failures k r B ≤ ρ

theorem stable {E : Family} {B : Cover} {F : offer}
    (he : ∀ A : ↥sets, ∀ x, eval k (E A) x = clear k A.val (B x))
    (hs : Preserves k B F) : PanelRecords.Stable k E (eval k F) := by
  intro A y
  by_cases h : Disjoint A.val (B (y+shift k A)) ∨ Disjoint A.val (B y)
  · obtain ⟨h₁,h₂⟩ := StableVertices.applicable k hs m A.val (PairMarkers.card k A)
      y _ rfl h
    exact Or.inl ⟨h₁,fun T ↦ by simp only [checkSet,he,shift,h₂]⟩
  push Not at h
  exact Or.inr (by simp [checkSet,he,clear,h.1,h.2])

theorem frequency (hk : FreeSet.Ready k) {E : Family} {B : Cover}
    (he : ∀ A : ↥sets, ∀ x, eval k (E A) x = clear k A.val (B x)) (r : ℕ) :
    PanelRecords.rare k E r = failures k r B := by
  have ht : m ≤ N := by
    have hh := hk.2.2.trans (Nat.log_le_self _ _)
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have : K ≤ K^5 := Nat.le_pow (by decide)
    omega
  have hp : 0 < ((N).choose m:ℝ) := by exact_mod_cast Nat.choose_pos ht
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  have hh : CleanTrials.rate (checkSet k E) y = CleanTrials.rate (CleanTrials.probe k (n := m) B) y :=
    Finset.expect_congr rfl fun A _ ↦ he A y
  refine if_congr ?_ rfl rfl
  rw [hh,CleanTrials.fraction,← mul_div_assoc,le_div_iff₀ hp,one_mul,Count]
  norm_cast

noncomputable def gates (P : Polynomial ℕ) := P + (Polynomial.X+1)*(P+2)

theorem grows (P : Polynomial ℕ) : P.eval k ≤ (gates P).eval k := by
  rw [gates,Polynomial.eval_add]
  exact Nat.le_add_right _ _

theorem convert (hk : FreeSet.Ready k) (P : Polynomial ℕ)
    {r : ℕ} {ρ : ℝ} {F : offer} (h : ByCount k (P.eval k) r ρ F) :
    PanelRecords.Certified k ((gates P).eval k) r ρ F := by
  obtain ⟨B,D,hb,hd,hp,hs,hu⟩ := h
  have hq (A : ↥sets) := CleanTrials.quiet k hb hd A.val
  choose E hE he using hq
  refine ⟨E,?_,PanelRecords.small_image k hp (fun A ↦ clear k A.val) he,
    stable k he hs,by rw [frequency k hk he]; exact hu⟩
  intro A
  refine TableMoment.grow (hE A) ?_
  rw [PairMarkers.card]
  have hh : m ≤ K := hk.2.2.trans (Nat.log_le_self _ _)
  simp only [gates,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat]
  exact (Nat.mul_le_mul_right _ hh).trans (Nat.le_add_left _ _)

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P Q : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i)))
    (h : ∀ᶠ i in atTop, ByCount i (P.eval i) (Q.eval i) (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  refine PanelRecords.secure hl (gates P) Q F
    (fun i ↦ TableMoment.grow (hf i) (grows i P)) hr ?_
  filter_upwards [h,FreeSet.ready] with i hi hk
  exact convert i hk P hi

/-! ## Allowing the unrecorded fraction to tend to zero -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k

def bits (b : ℕ) := b * span k / m

theorem gain (b : ℕ) : (2^bits k b)^m ≤ K^b := by
  rw [← pow_mul]
  calc
    _ ≤ 2^(b * span k) :=
      Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
    _ ≤ _ := by
      rw [mul_comm b,pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (Nat.succ_ne_zero k)) _

theorem useful {V : Rows} (b : ℕ)
    (hv : (V.card:ℝ) + m + (1/2:ℝ)^(bits k b)*N ≤ N) :
    Count k (K^b) V := by
  let t : ℝ := 2^bits k b
  have hp : 0 < t := by unfold t; positivity
  have h₁ : (m:ℝ) + t⁻¹*N ≤ ↑(N-V.card) := by
    rw [Nat.cast_sub (show V.card ≤ N by simpa using V.card_le_univ)]
    rw [one_div,inv_pow] at hv
    unfold t
    linarith
  have h₂ := CleanTrials.ratio _ (inv_nonneg.mpr hp.le) h₁
  rw [inv_pow,inv_mul_le_iff₀ (pow_pos hp _)] at h₂
  have ht : t^m ≤ (k+1:ℝ)^b := by unfold t; exact_mod_cast gain k b
  have hh := h₂.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  unfold Count
  exact_mod_cast hh

noncomputable def exceptions (b : ℕ) (B : Cover) :=
  𝔼 x, if ((B x).card:ℝ) + m + (1/2:ℝ)^(bits k b)*N ≤ N then (0:ℝ) else 1

theorem cost (b : ℕ) (B : Cover) : failures k (K^b) B ≤ exceptions k b B := by
  refine Finset.expect_le_expect fun x _ ↦ ?_
  by_cases h : ((B x).card:ℝ) + m + (1/2:ℝ)^(bits k b)*N ≤ N
  · rw [ite_eq_left (useful k b h),ite_eq_left h]
  rw [ite_eq_right h]
  split <;> norm_num

def BySize (gates b : ℕ) (ρ : ℝ) (F : offer) :=
  ∃ (B : Cover) (D : Dets), Records k D B ∧ (∀ i, Mixture wire (D i) gates) ∧ Few k B ∧
    Preserves k B F ∧ exceptions k b B ≤ ρ

end

/-- The required unrecorded fraction can tend to zero. The term m
accounts for sampling distinct positions without replacement. -/
theorem size_bound (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) {ρ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i))) (b : ℕ)
    (h : ∀ᶠ i in atTop, BySize i (P.eval i) b (ρ i) (F i)) :
    DigitSlice.Secure noise F := by
  refine secure hl P ((Polynomial.X+1)^b) F hf hr ?_
  filter_upwards [h] with i hi
  obtain ⟨B,D,hb,hd,hp,hs,he⟩ := hi
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact ⟨B,D,hb,hd,hp,hs,(cost i b B).trans he⟩

end FormalProof4FHE.LWE.GSWOneCircular.PanelVertices
