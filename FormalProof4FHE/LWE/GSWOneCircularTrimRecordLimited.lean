import FormalProof4FHE.LWE.GSWOneCircularTrimRecordGates

/-! # Keeping a prescribed fraction of unreported vertices -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TrimRecord
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open UniformCharge (eval)
open ExposedGroups (Records)

open CleanTrials (failures)

open DigitSlice (Observers)
open Tangent.Clique.Direct.Reorder.Block
open StableVertices (BySize Preserves)
open DiscTangent (Capped)
open NativeAdaptive (counter)
open FormalProof4FHE.BlockBinary

/-! ## Price and stability of reports with a bounded complement -/

section

noncomputable def budget (P : Polynomial ℕ) :=
  let d := 2 * (Polynomial.X+1)^5
  P + (d * (d*(P+1+1) + d*(4*d+2)) + d) + 1

section
variable (k : ℕ) {n : ℕ}
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)

theorem budget_eval (P : Polynomial ℕ) :
    (budget P).eval k = gates N (P.eval k) := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_one,gates,counter,adder,add_zero,
    Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]

theorem test {B : Cover} {D : Dets} {b : ℕ} (hr : Records k D B)
    (hd : ∀ i, Mixture wire (D i) b) (a : ℕ) :
    ∃ H : Dets, Records k H (fun y ↦ report (B y) a) ∧
      ∀ i, Mixture wire (H i) (gates N b) := by
  choose f hf he using fun i ↦ coin save (fun y ↦ decide (i ∈ B y)) (hd i)
    (by intro y; simpa only [decide_eq_true_eq] using! hr i y)
  let V : View k → Finset (Fin N) := fun x ↦ Finset.univ.filter fun i ↦ f i x
  have hv (i : Fin N) : Builds wire {fun x ↦ decide (i ∈ V x)} b := by
    simpa [V] using hf i
  have hu (y) : V (save y) = B y := by ext i; simp [V,he]
  refine ⟨fun i x ↦ pure (decide (i ∈ report (V x) a)),?_,
    fun i ↦ SecretFilter.deterministic k _ (membership_gate V hv a i)⟩
  intro i y
  by_cases hi : i ∈ report (B y) a <;> simp [eval,hu,hi]

theorem preserves {B : Cover} {F : offer} (hs : Preserves k B F) (a : ℕ) :
    Preserves k (fun y ↦ report (B y) a) F := by
  intro y x he hw
  obtain ⟨h₁,h₂⟩ := hs y x he (fun i hi ↦ hw i
    (hi.imp (fun h ↦ subset _ a h) (fun h ↦ subset _ a h)))
  exact ⟨h₁,congrArg (fun V ↦ report V a) h₂⟩

theorem limited (B : Cover) {q : ℝ} (hq : 0 ≤ q) :
    Capped k q (fun y ↦ report (B y) ⌊q*N⌋₊) := by
  intro y
  rw [complement]
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))

theorem failures_le (B : Cover) {p q l : ℝ} (hp : p+l ≤ 1)
    (hs : 1 ≤ (q-l)*N) :
    failures k (1-l) (fun y ↦ report (B y) ⌊q*N⌋₊) ≤ failures k p B := by
  refine Finset.expect_le_expect fun y _ ↦ ?_
  by_cases hy : ((B y).card:ℝ) ≤ p*N
  · have hu : (l*N:ℝ) ≤ (↑(N-(B y).card):ℝ) := by
      have hn : (B y).card ≤ N := by simpa using (B y).card_le_univ
      rw [Nat.cast_sub hn]
      linarith only [hy,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg N)]
    have hv : (l*N:ℝ) ≤ ⌊q*N⌋₊ := by linarith only [hs,Nat.lt_floor_add_one (q*N)]
    have hm : (l*N:ℝ) ≤ (↑(N - (report (B y) ⌊q*N⌋₊).card):ℝ) := by
      rw [complement,Nat.cast_min]
      exact le_min hu hv
    have hn : (report (B y) ⌊q*N⌋₊).card ≤ N := by
      simpa using (report (B y) ⌊q*N⌋₊).card_le_univ
    rw [Nat.cast_sub hn] at hm
    have hf : ((report (B y) ⌊q*N⌋₊).card:ℝ) ≤ (1-l)*N := by linarith only [hm]
    simp only [hy,hf,ite_true,le_refl]
  rw [ite_eq_right hy]
  split <;> norm_num

end

end

/-! ## Preparing a stable record for both sampling bounds -/

section
variable (k : ℕ) {n : ℕ}
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k

def Limited (b : ℕ) (l q ρ : ℝ) (F : offer) :=
  ∃ (B : Cover) (D : Dets), Records k D B ∧ (∀ i, Mixture wire (D i) b) ∧
    Capped k q B ∧ Preserves k B F ∧ failures k (1-l) B ≤ ρ

theorem expand (P : Polynomial ℕ) : P.eval k ≤ (budget P).eval k := by
  rw [budget_eval,gates]
  omega

theorem reduce (P : Polynomial ℕ) {p l q ρ : ℝ} (hq : 0 ≤ q) (hp : p+l ≤ 1)
    (hs : 1 ≤ (q-l)*N) {F : offer} (h : BySize k (P.eval k) p ρ F) :
    Limited k ((budget P).eval k) l q ρ F := by
  obtain ⟨B,D,hr,hd,he,hf⟩ := h
  obtain ⟨H,hH,h₀⟩ := test k hr hd ⌊q*N⌋₊
  rw [budget_eval]
  exact ⟨_,H,hH,h₀,limited k B hq,preserves k he _,(failures_le k B hp hs).trans hf⟩

end

theorem prepare (P : Polynomial ℕ) (F : Observers) {ρ : ℕ → ℝ}
    {p l q : ℝ} (hq : 0 ≤ q) (hl : l < q) (hp : p+l ≤ 1)
    (h : ∀ᶠ i in atTop, BySize i (P.eval i) p (ρ i) (F i)) :
    ∀ᶠ i in atTop, Limited i ((budget P).eval i) l q (ρ i) (F i) := by
  have he := StableVertices.room (p := l) (q := 1-q) (by linarith)
  filter_upwards [h,he] with i hi he'
  rw [show 1-(1-q)-l = q-l by ring] at he'
  exact reduce i P hq hp ((le_add_of_nonneg_left (Nat.cast_nonneg i)).trans he') hi

end FormalProof4FHE.LWE.GSWOneCircular.TrimRecord
