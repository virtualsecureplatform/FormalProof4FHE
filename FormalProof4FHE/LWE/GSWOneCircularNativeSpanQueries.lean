import FormalProof4FHE.LWE.GSWOneCircularNativeSpanLocal

/-! # Adaptive message queries and parities at the leaves -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

variable {n : ℕ}

theorem multiply_local {Z : Finset (Bits n)} {r : ℕ} {f : Bits n → ℝ}
    (h : LocalSum Z r f) {T : Finset (Fin n)} {v : Bits n → ℝ} (hv : LocalOn T v) :
    LocalSum Z (r + T.card) (fun s ↦ f s * v s) := by
  induction h with
  | term z hz A ha f hf =>
    have hu : (A ∪ T).card ≤ r + T.card := (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ha _)
    simp only [mul_assoc]
    apply LocalSum.term z hz _ hu (fun s ↦ f s * v s)
    intro s t he
    exact congrArg₂ (· * ·) (hf s t (fun i hi ↦ he i (Finset.mem_union_left _ hi)))
      (hv s t (fun i hi ↦ he i (Finset.mem_union_right _ hi)))
  | zero => simp only [zero_mul]; exact .zero
  | add f g _ _ ih jh => simp only [add_mul]; exact .add _ _ ih jh

/-- For each fixed unshifted batch, describe the probability of acceptance by
querying message coordinates one at a time. At a leaf a parity from Z is free.
Addition permits arbitrary finite sums, including mixtures. -/
inductive Queries (Z : Finset (Bits n)) : ℕ → (Bits n → ℝ) → Prop where
  | leaf (r : ℕ) (z : Bits n) (hz : z ∈ Z) (c : ℝ) :
      Queries Z r (fun s ↦ (Parity.walsh z s : ℝ) * c)
  | add {r : ℕ} {f g : Bits n → ℝ} (hf : Queries Z r f) (hg : Queries Z r g) :
      Queries Z r (fun s ↦ f s + g s)
  | node {r : ℕ} (i : Fin n) {f g : Bits n → ℝ} (hf : Queries Z r f) (hg : Queries Z r g) :
      Queries Z (r+1) (fun s ↦ if s i then f s else g s)

theorem queries_local {Z : Finset (Bits n)} {r : ℕ} {f : Bits n → ℝ}
    (h : Queries Z r f) : LocalSum Z r f := by
  induction h with
  | leaf r z hz c => exact .term z hz ∅ (by simp) _ (fun _ _ _ ↦ rfl)
  | add _ _ h g => exact .add _ _ h g
  | @node r i f g _ _ ih jh =>
    have hl (b : Bool) : LocalOn {i} (fun s ↦ if s i = b then (1:ℝ) else 0) := by
      intro s t he
      simp only [he i (Finset.mem_singleton_self _)]
    have hu := LocalSum.add _ _ (multiply_local ih (hl true)) (multiply_local jh (hl false))
    rw [Finset.card_singleton] at hu
    refine (show (fun s ↦ f s * (if s i = true then 1 else 0) +
        g s * (if s i = false then 1 else 0)) = (fun s ↦ if s i then f s else g s)
      from ?_) ▸ hu
    funext s
    cases s i <;> simp

theorem queries_const {Z : Finset (Bits n)} (hz : Parity.emptyBits ∈ Z) (r : ℕ) (c : ℝ) :
    Queries Z r (fun _ ↦ c) := by
  simpa [Parity.walsh,Parity.emptyBits,Parity.bitSign] using Queries.leaf r _ hz c

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "cardI" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Kernel" => Bits (dimension k) → Bits (dimension k) → ℝ

theorem radius_eventually (a : ℕ) :
    ∀ᶠ i in atTop, ∀ r, 2*a*r + dimension i ≤ a * dimension i →
      Radius (dimension i) (reserve i + i + 2) r := by
  filter_upwards [projection_space (2*a^2),eventually_ge_atTop 1] with i hi hi'
  intro r hr
  have hn : 0 < dimension i := by rw [dim_formula]; positivity
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega] at hr
    omega
  have h2 : 2*r ≤ dimension i := by
    apply Nat.le_of_mul_le_mul_left _ ha
    nlinarith only [hr,hn]
  have h3 : a^2 * (reserve i + i + 2) ≤ (i+1)^5 := by
    refine le_trans ?_ hi
    rw [mul_comm 2 (a^2),mul_assoc]
    apply Nat.mul_le_mul_left
    unfold reserve
    omega
  have hs : dimension i ≤ a * (dimension i - 2*r) := by
    rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    nlinarith only [hr]
  refine ⟨h2,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
  rw [← mul_pow]
  refine le_trans ?_ (Nat.pow_le_pow_left hs 2)
  have hu : 2 * (a^2 * (reserve i + i + 2)) ≤ dimension i := by
    rw [dim_formula]
    exact Nat.mul_le_mul_left 2 h3
  nlinarith only [Nat.mul_le_mul_left (dimension i) hu]

theorem queries_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (a : ℕ)
    (h : ∀ᶠ i in atTop, ∃ (Z : Finset (Bits (dimension i))) (r : ℕ), Z.card ≤ 2^i ∧
      2*a*r + dimension i ≤ a * dimension i ∧
      ∀ X, Queries Z r (response i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal (conditionalGap i (d i))) := by
  apply local_secure hl P d hd (fun _ ↦ 0) (by simp only [ENNReal.ofReal_zero]; exact negligible_zero)
  filter_upwards [h,radius_eventually a] with i hi hr
  obtain ⟨Z,r,hZ,hb,hq⟩ := hi
  refine ⟨Z,i,r,response i (d i),hZ,hr _ hb,fun X ↦ queries_local (hq X),?_,
    fun X t ↦ by rw [sub_self,abs_zero]⟩
  intro X t
  unfold response
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans ?_
  norm_num

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
