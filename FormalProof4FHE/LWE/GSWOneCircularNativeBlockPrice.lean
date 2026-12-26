import FormalProof4FHE.LWE.GSWOneCircularNativeBlockPad

/-! # Averaging over adaptively chosen subcubes of secrets -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeNoisy (test sample base length hint rate)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeBias (uniform_average)
open NativePad (encode freshAt fresh_eq)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Restriction (join masks Masks joined)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeNoisy (Fits Efficient slice shift average separated fixed)

/-! ## Uniform secret averages over adaptively selected free coordinates -/

section

variable {n : ℕ} (U : Bits n → Finset (Fin n))

def Apart (T : Finset (Fin n)) (s t : Bits n) := ∀ j, j ∉ T → t j = s j

def Consistent := ∀ s t, Apart (U s) s t → U t = U s

def exchange (p : Bits n × Bits n) :=
  (Interaction.replace (U p.1) p.1 p.2,Interaction.replace (U p.1) p.2 p.1)

theorem kept (T : Finset (Fin n)) (s t : Bits n) : Apart T s (Interaction.replace T s t) :=
  fun _ hj ↦ ite_eq_right hj

theorem exchange_twice (h : Consistent U) : Function.Involutive (exchange U) := by
  rintro ⟨s,t⟩
  simp only [exchange,h _ _ (kept _ _ _)]
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ U s <;> simp [Interaction.replace,hi]

theorem cell_mean (h : Consistent U) (f : Bits n → ℝ) :
    (𝔼 s, f s) = 𝔼 s, 𝔼 t, f (Interaction.replace (U s) s t) := by
  have he : (𝔼 p, f (exchange U p).1) = 𝔼 p : Bits n × Bits n, f p.1 :=
    Fintype.expect_equiv ⟨exchange U,exchange U,exchange_twice U h,exchange_twice U h⟩ _ _
      fun _ ↦ rfl
  simpa only [NativePad.avg_prod,Finset.expect_const Finset.univ_nonempty,exchange] using he.symm

variable {d : ℕ} {T : Finset (Fin n)} (hd : d ≤ T.card)
local notation "lay" => Interaction.layout hd

def exterior (s : Bits n) (b : Bits (n-d)) : Bits (n-d) :=
  fun i ↦ if lay (.inr i) ∈ T then b i else s (lay (.inr i))

theorem replace_eq (s : Bits n) (a : Bits d) (b : Bits (n-d)) :
    Interaction.replace T s (join lay Bool (a,b)) = join lay Bool (a,exterior hd s b) := by
  funext i
  obtain ⟨t,rfl⟩ := (Interaction.layout hd).surjective i
  cases t with
  | inl u =>
    have hu : lay (.inl u) ∈ T := Interaction.inside_sub hd
      (((Interaction.inside hd).orderIsoOfFin (Interaction.inside_card hd)) u).property
    simp [Interaction.replace,hu,Restriction.join]
  | inr u => simp [Interaction.replace,Restriction.join,exterior]

theorem average_cell (s : Bits n) (f : Bits n → ℝ) :
    (𝔼 t, f (Interaction.replace T s t)) =
      𝔼 b, 𝔼 a, f (join lay Bool (a,exterior hd s b)) := by
  have he := Fintype.expect_equiv (join lay Bool)
    (fun p ↦ f (Interaction.replace T s (join lay Bool p)))
    (fun t ↦ f (Interaction.replace T s t)) (fun _ ↦ rfl)
  rw [← he,NativePad.avg_prod,Finset.expect_comm]
  simp only [replace_eq hd]

theorem cell_kept (s : Bits n) (a : Bits d) (b : Bits (n-d)) :
    Apart T s (join lay Bool (a,exterior hd s b)) := by
  rw [← replace_eq hd]
  exact kept _ _ _

end

section
variable (k : ℕ) (χ : ProbComp (ZMod (modulus k)))
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)

local notation "Wires" => HelperEntropy.signals k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "trial" => Tangent.Twin.fixed χ (count k)

noncomputable def loss (F : Check) (s : Ks) :=
  |score (trial s) F - score unif F|

def Price (d r m : ℕ) (δ : ℝ) :=
  ∀ (e : Fin d ⊕ Fin (N-d) ≃ Fin N) (b : Bits (N-d))
    (L : Type) [Fintype L], Fintype.card L ≤ m →
    ∀ (z : Bits d → L) (F : L → (Check)), (∀ l, Mixture Wires (F l) r) →
      (𝔼 a, loss k χ (F (z a)) (join e Bool (a,b))) ≤ δ

theorem pricing (d : ℕ → ℕ) (hl : Hard d) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, Price i (narrow i) (d i) (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := short_secure d hl (queryPoly P) J
  refine ⟨ε,he,?_⟩
  intro i e b L hL hj z F hf
  have hu := h i L hj z (fun l ↦ pad i e b (F l)) (fun l ↦ pad_gate i e b _ P (hf l))
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) hu
  intro a _
  exact congrArg abs (congrArg₂ (· - ·) (pad_real i (narrow i) e b a (F (z a)))
    (pad_fair i e b (F (z a))))

end

/-! ## Averaging the block bound over cells with short summaries -/

section

variable (k : ℕ) (χ : ProbComp (ZMod (modulus k)))
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k

local notation "Wires" => HelperEntropy.signals k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "trial" => Tangent.Twin.fixed χ (count k)
local notation "Cells" => Finset (Fin (dimension k))

abbrev Line := Obs → ℝ

noncomputable def row (F : Check) : Line k := fun X ↦ Pr[= true | F X].toReal

theorem loss_row (F G : Check) (h : row k F = row k G) (s : Ks) :
    loss k χ F s = loss k χ G s := by
  simp only [loss,score,PartialSearch.event,show ∀ X, Pr[= true | F X].toReal =
    Pr[= true | G X].toReal from fun X ↦ congrFun h X]

theorem loss_unit (F : Check) (s : Ks) : loss k χ F s ≤ 1 := by
  have h (P : ProbComp Obs) : score P F ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
  exact abs_sub_le_iff.mpr ⟨by linarith [(h (trial s)).2,(h unif).1],
    by linarith [(h (trial s)).1,(h unif).2]⟩

def Few (F : Ks → (Check)) (T : Cells) (s : Ks) (m : ℕ) :=
  ∃ L : Finset (Line k), L.card ≤ m ∧ ∀ t, Apart T s t → row k (F t) ∈ L

theorem choose_rows (F : Ks → (Check)) (T : Cells) (s : Ks) (m : ℕ) (h : Few k F T s m) :
    ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ m ∧
      ∃ (z : Ks → L) (G : L → Ks), ∀ t, Apart T s t → row k (F t) = row k (F (G (z t))) := by
  obtain ⟨A,ha,hb⟩ := h
  let B := A.filter fun f ↦ ∃ t, f = row k (F t)
  have hc (t) (ht : Apart T s t) : row k (F t) ∈ B :=
    Finset.mem_filter.mpr ⟨hb t ht,t,rfl⟩
  choose G hg using fun f : ↥B ↦ (Finset.mem_filter.mp f.property).2
  let z : Ks → ↥B := fun t ↦
    if ht : Apart T s t then ⟨_,hc t ht⟩ else ⟨_,hc s (fun _ _ ↦ rfl)⟩
  refine ⟨↥B,inferInstance,?_,z,G,fun t ht ↦ ?_⟩
  · rw [Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans ha
  rw [← hg]
  simp only [z,dite_eq_left ht]

theorem priced_cell {d r m : ℕ} {δ : ℝ} (hp : Price k χ d r m δ) (F : Ks → (Check))
    (hf : ∀ s, Mixture Wires (F s) r) (T : Cells) (s : Ks) (ht : d ≤ T.card)
    (hm : Few k F T s m) :
    (𝔼 t, loss k χ (F (Interaction.replace T s t)) (Interaction.replace T s t)) ≤ δ := by
  obtain ⟨L,hL,hj,z,G,hz⟩ := choose_rows k F T s m hm
  rw [average_cell ht s (fun t ↦ loss k χ (F t) t)]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  let e := Interaction.layout ht
  let u := exterior ht s b
  let w (a : Bits d) := join e Bool (a,u)
  have hb := hp e u L hj (z ∘ w) (F ∘ G) (fun l ↦ hf _)
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) hb
  intro a _
  exact loss_row k χ _ _ (hz (w a) (cell_kept ht s a b)) _

noncomputable def shortfall (d : ℕ) (T : Cells) : ℝ := if T.card < d then 1 else 0

theorem priced {d r m : ℕ} {δ : ℝ} (hp : Price k χ d r m δ) (hδ : 0 ≤ δ) (F : Ks → (Check))
    (hf : ∀ s, Mixture Wires (F s) r) (U : Ks → Cells) (hu : Consistent U)
    (hm : ∀ s, Few k F (U s) s m) :
    (𝔼 s, loss k χ (F s) s) ≤ δ + 𝔼 s, shortfall k d (U s) := by
  rw [cell_mean U hu (fun s ↦ loss k χ (F s) s)]
  conv_rhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty δ,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  unfold shortfall
  split
  next h =>
    exact (Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ loss_unit k χ _ _)).trans
      (le_add_of_nonneg_left hδ)
  next h =>
    rw [add_zero]
    exact priced_cell k χ hp F hf (U s) s (by omega) (hm s)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
