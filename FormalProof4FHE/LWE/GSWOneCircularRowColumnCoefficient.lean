import FormalProof4FHE.LWE.GSWOneCircularGridRankSecurity
import FormalProof4FHE.LWE.GSWOneCircularDigitSliceSecurity

/-! # Sampling a single column of mask digits -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowColumn
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

/-! ## The exact Walsh coefficient on a translated stored sample -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "testLaw" => NativeHints.translated k

local notation "RingK" => ZMod (modulus k)

local notation "Col" => Fin (count k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Draw" => Bits (dimension k) → HelperEntropy.Observation k

def change (c : Col) (j : ℕ) (x : Ks) (y : RingK) :=
  addAt k c ((2:RingK)^j • (binaryEmbed x : V)) y

noncomputable def rate (D : offer) (c : Col) (s : Ks) (z : Obs) (y : RingK) :=
  score (testLaw s (z + (0,Pi.single c y))) D

noncomputable def branch (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs)
    (x : Ks) (y : RingK) :=
  score (testLaw s (z + change k c j x y)) D

theorem move (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs) (x : Ks) (y : RingK) :
    branch k D c j s z x y = rate k D c s z (y - 2^j*(countAt x s:RingK)) := by
  let a : V := (2:RingK)^j • (binaryEmbed x : V)
  let B := DigitSlice.maskAt k c a
  have hh : Pi.single c y - binaryEmbed s ᵥ* B =
      Pi.single c (y - 2^j*(countAt x s:RingK)) := by
    have he := DigitSlice.addAt_offset k s c a y
    rw [show binaryEmbed s ⬝ᵥ a = 2^j*(countAt x s:RingK) by
      rw [show a = (2:RingK)^j • (binaryEmbed x : V) from rfl,dotProduct_smul,
        DigitSlice.picked,smul_eq_mul]] at he
    exact he
  rw [branch,rate,PairBalance.eval,PairBalance.eval]
  refine Fintype.expect_equiv (Equiv.addRight B) _ _ fun A ↦ ?_
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  apply congrArg (test k D)
  change (A,binaryEmbed s ᵥ* A + e) + (z + (B,Pi.single c y)) =
    (A+B,binaryEmbed s ᵥ* (A+B) + e) + (z + (0,_))
  rw [← hh,vecMul_add]
  apply Prod.ext
  · simp only [Prod.fst_add,add_zero]
    abel
  simp only [Prod.snd_add]
  abel

theorem exact_slice (D : offer) (c : Col) (j : ℕ) (s : Ks) (z : Obs) :
    probe s (fun x ↦ layer k j (branch k D c j s z x) 0) =
      layer k j (rate k D c s z) 0 := by
  unfold NativeDiagonal.probe
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro x _
  have hh : layer k j (branch k D c j s z x) 0 =
      layer k j (rate k D c s z) (0-2^j*(countAt x s:RingK)) := by
    simp only [layer,avg,move,zero_add,sub_add_eq_add_sub]
  dsimp only
  rw [hh,DigitSlice.anti_nat,DigitSlice.wave,← mul_assoc,← sq,← pow_mul,
    Nat.mul_comm (countAt x s) 2,pow_mul]
  norm_num

theorem probe_avg (s : Ks) (j : ℕ) (f : (Ks) → RingK → ℝ) :
    probe s (fun x ↦ avg k j (f x) 0) =
      𝔼 u : RingK, probe s (fun x ↦ f x (2^j*u)) := by
  simp only [NativeDiagonal.probe,avg,zero_add,Finset.mul_expect]
  rw [Finset.expect_comm]

theorem avg_bound (j : ℕ) (f : (Ks) → (Ks) → RingK → ℝ) {ε : ℝ}
    (h : ∀ y, (𝔼 s, |probe s (fun x ↦ f s x y)|) ≤ ε) :
    (𝔼 s, |probe s (fun x ↦ avg k j (f s x) 0)|) ≤ ε := by
  simp_rw [probe_avg]
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun u _ ↦ h _

theorem difference (D : offer) (c : Col) (j : ℕ) (Z : Draw) {ε : ℝ}
    (h : ∀ y, (𝔼 s, |probe s (fun x ↦ branch k D c j s (Z s) x y)|) ≤ ε) :
    (𝔼 s, |layer k j (rate k D c s (Z s)) 0|) ≤ ε + ε := by
  let f := fun s ↦ branch k D c j s (Z s)
  refine le_trans ?_ (add_le_add (avg_bound k (j+1) f h) (avg_bound k j f h))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← exact_slice]
  simp only [layer,NativeDiagonal.probe_linear,f]
  exact abs_sub _ _

end

/-! ## Selected Walsh coefficients after the binary projection -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k

local notation "RingK" => ZMod (modulus k)
local notation "t" => Nat.nthRoot 16 k

local notation "Col" => Fin (count k)
local notation "Draw" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Sq" => Bits (dimension k) → Bits (dimension k) → ℝ
local notation "sample" => BinaryAux.draw k

noncomputable def panel (D : offer) (c : Col) (j : ℕ) (Z : Draw) (X : Obs) : Sq :=
  fun s x ↦ test k D (X + Z s + change k c j x 0)

def Flat (D : offer) (c : Col) (j : ℕ) (Z : Draw) (r : ℕ) :=
  ∀ X, energy (panel k D c j Z X) ≤ r

theorem table_bound (D : offer) (c : Col) (j : ℕ) (Z : Draw) {r : ℕ}
    (h : Flat k D c j Z r) {J : Type} [Fintype J] (a : (Ks) → J) (v : J → Obs) :
    (𝔼 s, |probe s (panel k D c j Z (v (a s)) s)|) ≤
      Real.sqrt (Fintype.card J * ((r:ℝ) / 2^N)) := by
  let b := fun i s ↦ probe s (panel k D c j Z (v i) s)
  have he (i : J) : (𝔼 s, b i s ^ 2) ≤ (r:ℝ) / 2^N := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
      Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (h (v i)) (by positivity)
  apply Real.le_sqrt_of_sq_le
  refine (CommonResponse.jensen _).trans ?_
  simpa only [sq_abs] using HintProfile.select a (fun i s ↦ b i s ^ 2) (fun _ _ ↦ sq_nonneg _) he

noncomputable def compressed (d : ℕ) (D : offer) (c : Col) (j : ℕ)
    (s : Ks) (z : Obs) (x : Ks) (y : RingK) :=
  score (compressedView k d s (z + change k c j x y)) D

theorem model (d : ℕ) (D : offer) (c : Col) (j : ℕ) (s : Ks) (Z : Draw) (y : RingK) :
    probe s (fun x ↦ compressed k d D c j s (Z s) x y) =
      expectation (sample d) (fun f ↦ probe s (panel k D c j Z (f s + (0,Pi.single c y)) s)) := by
  have ht (X : Obs) (x : Ks) :
      X + (Z s + change k c j x y) =
        X + (0,Pi.single c y) + Z s + change k c j x 0 := by
    simp only [change,addAt,Pi.single_zero]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel
  simp only [NativeDiagonal.probe,compressed,compressedView,score,panel,test,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,PartialSearch.event,expectation_pure,ht]
  simp only [expectation,Finset.mul_sum,Finset.expect_sum_comm,Finset.mul_expect]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact Finset.expect_congr rfl fun x _ ↦ mul_left_comm _ _ _

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (abs_mean)

theorem arbitrary {α β : Type} [Fintype α] [Fintype β] (P : ProbComp α)
    (v : β → ℝ) (f : β → α → ℝ) {r : ℝ} (e : ∀ s, v s = expectation P (f s))
    (h : ∀ i ∈ support P, (𝔼 s, |f s i|) ≤ r) : (𝔼 s, |v s|) ≤ r := by
  simp_rw [e]
  refine (Finset.expect_le_expect fun s _ ↦ abs_mean P (f s)).trans ?_
  rw [← NativeSpread.finite_swap]
  exact (Mini.Remix.Roll.Wet.supported P h).trans_eq (expectation_const P r)

theorem indexed {S' B' L : Type} [Fintype S'] [DecidableEq S'] [Fintype B']
    (P : ProbComp (S' → B')) (v : S' → ℝ) (g : S' → B' → ℝ) {t' : ℝ}
    (h : ∀ (a : S' → L) (b : L → B'), (𝔼 s, |g s (b (a s))|) ≤ t')
    (hp : ∀ X ∈ support P, ∃ (a : S' → L) (b : L → B'), ∀ s, X s = b (a s))
    (he : ∀ s, v s = expectation P (fun X ↦ g s (X s))) : (𝔼 s, |v s|) ≤ t' := by
  refine arbitrary P v (fun s X ↦ g s (X s)) he ?_
  intro X hX
  obtain ⟨a,b,hb⟩ := hp X hX
  simp only [hb]
  exact h a b

theorem model_bound (d : ℕ) (D : offer) (c : Col) (j : ℕ) (Z : Draw) {r : ℕ}
    (h : Flat k D c j Z r) (y : RingK) :
    (𝔼 s, |probe s (fun x ↦ compressed k d D c j s (Z s) x y)|) ≤
      Real.sqrt (Fintype.card (BinaryAux.Image k d) * ((r:ℝ) / 2^N)) := by
  let g := fun (s : Ks) (X : Obs) ↦ probe s (panel k D c j Z (X + (0,Pi.single c y)) s)
  refine indexed (L := BinaryAux.Image k d) (sample d)
    (fun s ↦ probe s (fun x ↦ compressed k d D c j s (Z s) x y)) g ?_
    (BinaryAux.draw_short k d) ?_
  · intro a b
    have ht := table_bound k D c j Z h a (fun i ↦ b i + (0,Pi.single c y))
    dsimp [g] at *
    exact ht
  intro s
  exact model k d D c j s Z y

end

end FormalProof4FHE.LWE.GSWOneCircular.RowColumn
