import FormalProof4FHE.LWE.GSWOneCircularNativeParityRows

/-! # Unconditional circular security for bounded-depth observers -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativePublic (bump)
open NativeHalf (after applyStep halve roll)
open BooleanRestriction (Short Formula Average bitValue Tape sample)

/-! ## Control columns in the fresh GSW circular-security game -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "Col" => Fin (count k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "mark" => stamp (native k) (publicSamples k)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativePublic (run)
local notation "q" => modulus k
local notation "R" => wideRadius k
local notation "t" => retries k

local notation "Pool" => Fin (k+1) × Fin (k+1) ↪ Fin (dimension k)
local notation "Choice" => Fin (k+1) → Fin (k+1)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "view" => StoredParity.Circuit.View k
open BooleanRestriction (Literal Observer unary AC0)

def Control (j : Col) := ∀ a, j ≠ row a

theorem control_of_offset (s : Ks) (j : Col) (h : offset s (mark s) j ≠ 0) : Control k j := by
  intro a he
  apply h
  subst j
  have hx := NativeHalf.public_clean k a s
  rw [offset,Pi.sub_apply,hx.2]
  simp only [vecMul,dotProduct,hx.1,mul_zero,Finset.sum_const_zero,sub_zero]

noncomputable def conditional (D : Ks → offer) :=
  𝔼 s, |run (fresh k) s (mark s) (rawTest (D s)) - run (fresh k) s 0 (rawTest (D s))|

theorem advantage_le (D : offer) :
    advantage g N pub (fresh k) D ≤ conditional k (fun _ ↦ D) := by
  change |score realView D - score zeroView D| ≤ _
  have hz : score zeroView D = 𝔼 s, run (fresh k) s 0 (rawTest D) := by
    rw [Tangent.Clique.Direct.Complement.zero_score]
    simp only [run,add_zero]
  rw [NativePublic.real_eq,hz,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

noncomputable def charge (ε : ℝ) := price R t N M W (k+1) (k+1) ε

def Restricted (P : Col → Pool) (ε : ℝ) (D : Ks → offer) :=
  ∀ s j, Control k j → ∀ a : Choice, Quiet j (selectRow (P j) a) ε (rawTest (D s))

theorem finite (P : Col → Pool) {ε : ℝ} (hε : 0 ≤ ε) (D : Ks → offer) (hd : Restricted k P ε D) :
    conditional k D ≤ charge k ε := by
  refine averaged R t (show q = 2^W by unfold modulus; rfl) (by unfold width scale; positivity)
    hε P mark (fun s ↦ rawTest (D s)) ?_
  exact fun s j h ↦ hd s j (control_of_offset k s j h)

def pool : Pool :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by
    rw [dim_formula,← sq]
    exact (Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 2 ≤ 5)).trans
      (Nat.le_mul_of_pos_left _ (by decide))))

theorem literal {j : Col} {e : Fin (k+1) ↪ Fin N} {X : Bits (k+1) → Obs}
    (h : Slice j e X) (f : view → Bool) (hf : f ∈ S) :
    Literal (f ∘ fun x ↦ save (X x)) := by
  obtain ⟨_,⟨⟨z,c,b⟩,rfl⟩,rfl⟩ := hf
  simp only [Function.comp_def,readView_storeTranscript]
  cases z with
  | none =>
    apply unary _ 0
    intro x y _
    simp only [bit,h.1 x y]
  | some r =>
    have he : ∃ i : Fin (k+1), ∀ x y : Bits (k+1), x i = y i → (X x).1 r c = (X y).1 r c := by
      by_cases hr : ∃ i, e i = r
      · obtain ⟨i,rfl⟩ := hr
        refine ⟨i,fun x y hxy ↦ h.2 (e i) c x y ?_⟩
        intro z hz _
        rwa [e.injective hz]
      · exact ⟨0,fun x y _ ↦ h.2 r c x y (fun i hi _ ↦ (hr ⟨i,hi⟩).elim)⟩
    obtain ⟨i,hi⟩ := he
    apply unary _ i
    intro x y hxy
    simp only [bit,hi x y hxy]

def Local (P : Col → Pool) (m d : ℕ) (D : Ks → offer) :=
  ∀ s j, Control k j → ∀ (a : Choice) (X : Bits (k+1) → Obs),
    Slice j (selectRow (P j) a) X → Average m d (fun x ↦ Sketch.accept (D s (save (X x))))

theorem local_of_observer (P : Col → Pool) {m d : ℕ} (D : Ks → offer)
    (hd : ∀ s, BooleanRestriction.Observer S m d (D s)) : Local k P m d D := by
  intro s j _ a X hx
  exact (hd s).average _ (literal k hx)

end

/-! ## Statistical security for bounded-depth observations -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
abbrev Pools (k : ℕ) := Fin (count k) → Fin (k+1) × Fin (k+1) ↪ Fin (dimension k)
abbrev Informed (k : ℕ) := Bits (dimension k) → ViewObserver k

theorem charge_negligible {ε : ℕ → ℝ} (h : negligible (fun k ↦ ENNReal.ofReal (ε k))) :
    negligible (fun k ↦ ENNReal.ofReal (charge k (ε k))) := by
  have hl := NativeHalf.loss_small
  have ht := negligible_ofReal_add (negligible_ofReal_add h h) (negligible_ofReal_add hl hl)
  have hm := scaled rowPolynomial (scaled ((Polynomial.X+1)^2) ht)
  have hh := scaled rowPolynomial (scaled (Polynomial.X+1) DiscreteGaussianTail.half_pow_negligible)
  refine negligible_of_le ?_ (negligible_ofReal_add hm hh)
  intro i
  apply ENNReal.ofReal_le_ofReal
  simp only [charge,price,bound,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,rowPolynomial_eval,← two_mul]
  refine add_le_add le_rfl ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem restricted_secure (P : ∀ k, Pools k) (D : ∀ k, Informed k) {ε : ℕ → ℝ}
    (hε : ∀ k, 0 ≤ ε k) (he : negligible (fun k ↦ ENNReal.ofReal (ε k)))
    (hd : ∀ᶠ k in atTop, Restricted k (P k) (ε k) (D k)) :
    negligible (fun k ↦ ENNReal.ofReal (conditional k (D k))) := by
  refine negligible_of_eventuallyLE ?_ (charge_negligible he)
  filter_upwards [hd] with k h
  exact ENNReal.ofReal_le_ofReal (finite k _ (hε k) (D k) h)

theorem local_secure (P : ∀ k, Pools k) (D : ∀ k, Informed k) (B : Polynomial ℕ) (d : ℕ)
    (hd : ∀ᶠ k in atTop, Local k (P k) (B.eval k) d (D k)) :
    negligible (fun k ↦ ENNReal.ofReal (conditional k (D k))) := by
  apply restricted_secure P D (fun k ↦ rate_nonneg d (B.eval k) k) (rate_negligible d B)
  filter_upwards [hd,eventual_corr d] with k h he
  intro s j hj a X hx
  exact he _ _ (h s j hj a X hx)

theorem original (P : ∀ k, Pools k) (D : ∀ k, ViewObserver k) (B : Polynomial ℕ) (d : ℕ)
    (hd : ∀ᶠ k in atTop, Local k (P k) (B.eval k) d (fun _ ↦ D k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) :=
  negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (advantage_le k (D k)))
    (local_secure P (fun k _ ↦ D k) B d hd)

/-- The full stored view is present. The observer is randomized AC⁰. -/
theorem ac0_original (D : ∀ k, ViewObserver k) (hd : BooleanRestriction.AC0 D) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨d,B,h⟩ := hd
  exact original (fun k _ ↦ pool k) D B d
    (Eventually.of_forall fun k ↦ local_of_observer k _ _ fun _ ↦ h k)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeParity
