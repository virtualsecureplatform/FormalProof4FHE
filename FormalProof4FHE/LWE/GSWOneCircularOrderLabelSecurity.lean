import FormalProof4FHE.LWE.GSWOneCircularOrderLabelTests

/-! # The full stored comparison with nonlinear order labels -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrderLabel
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open SecretCube (Chart rotated move reorder act localGap fill build test Ready penalty)

/-! ## A comparison for each fixed order on the original key -/

section

variable {n m u q w : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Tickets" => Bits u
local notation "SmallBatch" => BatchTranscript (ZMod q) u m
variable {l : ℕ}
variable (P : Fin u × Fin (l+1) × Bool ↪ Fin n)

variable [NeZero q]

omit [NeZero q] in
theorem undo (x : Tickets) (X : Raw) :
    reorder P x (reorder P x X) = X := by
  exact Prod.ext (Matrix.ext fun i j ↦
    congrArg (fun a ↦ X.1 a j) (SecretCube.involutive P x i)) rfl

theorem centered (χ : ProbComp Q) (C : Chart n m u q) (s : K) (v : Body)
    (hk : C.key = rotated P s) (hv : C.shift = fun _ ↦ v) (F : Test) (x : Tickets) :
    |run χ s (0,v) F - score ($ᵗ Raw) F| ≤
      𝔼 A, |score (Tangent.Twin.fixed χ m x) (test C A (F ∘ reorder P x)) -
        score ($ᵗ SmallBatch) (test C A (F ∘ reorder P x))| := by
  have he (X : Raw) : accept (F ∘ reorder P x) (reorder P x X) = accept F X := by
    simp [NativeParity.accept,undo]
  have hf := SecretCube.matched C χ x (F ∘ reorder P x)
  rw [hk,hv,SecretCube.fixed P χ s x v F _ he] at hf
  have hu := SecretCube.independent C (F ∘ reorder P x)
  rw [SecretCube.ideal P x F _ he] at hu
  rw [← hf,← hu,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

/-! ## Finite bounds with every public sample and response included -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "q" => modulus k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "gapOf" => advantage (native k) N (publicSamples k) (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "Body" => Correction.Affine.Body k
local notation "Tickets" => Bits u

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)
local notation "blockTest" D:arg y:arg => combined k (active k) D y

variable (L : Fin u × Fin (l+1) × Bool ↪ Fin (dimension k))
open SecretCube (release tags piece)

local notation "loss" => u * ((1:ℝ)/q)

theorem compare (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (D : offer) (hd : Mixture S D (P.eval k)) (hc : Reads k L b D)
    (s : Ks) (hs : Ready (tail L) s) (v : Body) (Y : O) :
    |run (fresh k) s (0,v) (rawTest (blockTest D Y)) -
      score fair (rawTest (blockTest D Y))| ≤ δ + loss := by
  obtain ⟨C,hk,hv,hh⟩ := anchor L s hs v
  have ht (x : Tickets) := centered L (fresh k) C s v hk hv (rawTest (blockTest D Y)) x
  have h := Finset.expect_le_expect (s := Finset.univ) (fun x _ ↦ ht x)
  rw [Finset.expect_const Finset.univ_nonempty] at h
  exact h.trans (uniform k L P hp hδ C hh D hd hc Y)

theorem conditional (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (D : offer) (hd : Mixture S D (P.eval k)) (hc : Reads k L b D)
    (s : Ks) (hs : Ready (tail L) s) :
    |run (fresh k) s (mark s) (rawTest D) - run (fresh k) s 0 (rawTest D)| ≤
      (δ + loss) + (δ + loss) := by
  rw [NativeParity.offset_run (fresh k) s (mark s),← mix_same k s,two_stages]
  have hz : (0 : Obs) = (0,mix k (active k) 0 0) := by rw [mix_zero]; rfl
  rw [hz,two_stages]
  apply iid_average
  intro Y _
  exact (abs_sub_le _ _ _).trans (add_le_add
    (compare k L P hp hδ D hd hc s hs _ Y)
    ((abs_sub_comm _ _).le.trans (compare k L P hp hδ D hd hc s hs _ Y)))

theorem finite (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (D : offer) (hd : Mixture S D (P.eval k)) (hc : Reads k L b D) :
    gapOf D ≤ (δ + loss) + (δ + loss) + u * (1/2:ℝ)^l := by
  have h (s : Ks) :
      |run (fresh k) s (mark s) (rawTest D) - run (fresh k) s 0 (rawTest D)| ≤
        (δ + loss) + (δ + loss) + penalty (tail L) s := by
    by_cases hs : Ready (tail L) s
    · exact le_add_of_le_of_nonneg (conditional k L P hp hδ D hd hc s hs)
        (SecretCube.penalty_nonneg _ _)
    refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_ (SecretCube.penalty_one _ _ hs))
    have ha := NativeParity.run_range (fresh k) s (mark s) (rawTest D)
    have hb := NativeParity.run_range (fresh k) s 0 (rawTest D)
    exact abs_sub_le_iff.mpr ⟨by linarith [ha.2,hb.1],by linarith [hb.2,ha.1]⟩
  refine (NativeParity.advantage_le k D).trans ?_
  refine (Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ h s)).trans_eq ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,SecretCube.mean_penalty]

end

/-! ## Nonlinear information about every hidden bit at once -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

local notation "Board" i:arg d:arg =>
  Fin (d (atRoot i)) × Fin (i+1) × Bool ↪ Fin (dimension i)

theorem available (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) :
    ∀ᶠ i in atTop, Nonempty (Board i d) := by
  filter_upwards [smaller,eventually_ge_atTop 162] with i hs hi
  have hq := PrecisionGates.at_root i (by omega)
  have hx : d (atRoot i) ≤ 162*(i+1)^3 := by
    refine (hd _).trans ?_
    rw [dim_formula]
    calc
      _ = 2*((atRoot i+1)^2)^2*(atRoot i+1) := by ring
      _ ≤ 2*(9*(i+1))^2*(i+1) := by gcongr
      _ = _ := by ring
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,dim_formula]
  calc
    _ ≤ ((i+1)*(i+1)^3)*((i+1)*2) := by
      gcongr
      exact hx.trans (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ L : Board i d, Reads i L (J.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,hε,h⟩ := RowSwap.price d hd hl (queryPoly P) J
  have ht : negligible (fun i ↦ ENNReal.ofReal ((d (atRoot i):ℝ) * (1/2:ℝ)^i)) := by
    refine negligible_of_eventuallyLE ?_ (scaled size DiscreteGaussianTail.half_pow_negligible)
    filter_upwards [smaller] with i hi
    apply ENNReal.ofReal_le_ofReal
    rw [size_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (hd _).trans (by rw [dim_formula,dim_formula]; gcongr)
  have hq : negligible (fun i ↦ ENNReal.ofReal ((d (atRoot i):ℝ) * ((1:ℝ)/modulus i))) := by
    refine negligible_of_le ?_ ht
    intro i
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi : i ≤ (i+1)^2 := by nlinarith
    simp only [modulus,scale,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hi)
  have hw := negligible_ofReal_add hε hq
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add hw hw) ht)
  filter_upwards [h,hc] with i hi hh
  obtain ⟨L,hL⟩ := hh
  exact ENNReal.ofReal_le_ofReal (finite i L P hi.2 hi.1 (D i) (he i) hL)

def weight {u : ℕ} (x : Bits u) := (Finset.univ.filter (fun i ↦ x i = true)).card

theorem weight_le {u : ℕ} (x : Bits u) : weight x ≤ u := by
  simpa only [weight,Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun i ↦ x i = true))

/-- The order count may be used together with the unordered arrays. -/
theorem count_orders (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ L : Board i d, ∀ X Y,
      SecretCube.release i L X = SecretCube.release i L Y →
      weight (order i L X) = weight (order i L Y) →
      accept (liftObserver (native i) (dimension i) (publicSamples i) (D i)) X =
      accept (liftObserver (native i) (dimension i) (publicSamples i) (D i)) Y) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply original d hd hl P (size+1) D he
  filter_upwards [smaller,hc] with i hi hh
  obtain ⟨L,hL⟩ := hh
  have hm : d (atRoot i) ≤ dimension i := (hd _).trans (by rw [dim_formula,dim_formula]; gcongr)
  rw [Polynomial.eval_add,size_eq,Polynomial.eval_one]
  exact ⟨L,fun _ x ↦ ⟨weight x,Nat.lt_succ_of_le ((weight_le x).trans hm)⟩,
    fun X Y h t ↦ hL X Y h (congrArg Fin.val t)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.OrderLabel
