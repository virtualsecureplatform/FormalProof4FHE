import FormalProof4FHE.LWE.GSWOneCircularProjectionCellsSecurity

/-! # Conditional binary LWE bounds for an array sharing one matrix -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionConcentration
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (padding)
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open NativeBias (uniform_average)
open NativeOrientation (unpacked shiftedMean)
open NativeDisclosure (showBits restored)
open NativeWindow (sample sample_size)
open OrientationBudget (rounds ratio)
open ProjectionSize (Enough)

open LeftoverHash (binarySubsetSum)
open NativeBias (correlated independentMean)
open HelperEntropy (exchange)

open NativeBias (replace coins refresh columns shortMask takeRows)
open NativeAux (abs_average)
open Amplify (swapE pure_flag)
open NativeHints (translated)
open HelperEntropy (modulus_split)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

/-! ## Binary LWE with the absolute value inside the public matrix average -/

section

variable {m n d r v : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "Public" => Matrix (Fin d) (Fin r) V
local notation "Seed" => Bits d × (Fin r → V) × (Fin r → V)
local notation "Raw" => BatchTranscript V d r

def trial (b : Bool) (A : Public) (a : Seed) := if b then NativeBias.row A a else a.2.2

noncomputable def gain (η : ProbComp V) (F : Raw → Bool) (b : Bool) (A : Public) :=
  expectation (coins d r η) fun a ↦ flag (F (A,trial b A a) = true)

def pair (F : Raw → Bool) (b : Bool) (a : Seed) (Y : Raw) :=
  F Y && F (Y.1, trial b Y.1 a)

theorem joint (x y : Bool) :
    flag ((x && y) = true) = flag (x = true) * flag (y = true) := by
  cases x <;> cases y <;> simp [flag]

theorem right {X : Type} [Fintype X] (μ : ProbComp X) (f : X → ℝ) (v : ℝ) :
    (expectation μ fun x ↦ f x * v) = expectation μ f * v := by
  simp_rw [mul_comm _ v]
  exact expectation_const_mul _ _ _

theorem factor (η : ProbComp V) (F : Raw → Bool) (b c : Bool) :
    (𝔼 A, gain η F c A * gain η F b A) =
      expectation (coins d r η) fun a ↦ 𝔼 A, gain η (pair F b a) c A := by
  rw [exchange]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  simp only [gain,pair,joint]
  simp only [right,expectation_const_mul]

def Good (η : ProbComp V) (F : Raw → Bool) (δ : ℝ) :=
  ∀ b a, LearningWithErrors.realAdvantage (binary d r η)
    (fun Y ↦ pure (pair F b a Y)) ≤ δ

theorem mixed (η : ProbComp V) (F : Raw → Bool) {δ : ℝ} (h : Good η F δ) (b : Bool) :
    |𝔼 A, (gain η F true A - gain η F false A) * gain η F b A| ≤ δ := by
  simp only [sub_mul,Finset.expect_sub_distrib,factor]
  exact NativeBias.iid_average _ _ _ fun a _ ↦
    (NativeBias.challenge η (pair F b a)).le.trans (h b a)

theorem fixed_matrix (η : ProbComp V) (F : Raw → Bool) {δ : ℝ} (h : Good η F δ) :
    (𝔼 A, |gain η F true A - gain η F false A|) ≤ Real.sqrt (δ + δ) := by
  apply Real.le_sqrt_of_sq_le
  refine (Tangent.mean_square _).trans ?_
  have ht := (le_abs_self _).trans (mixed η F h true)
  have hf := (neg_le_abs _).trans (mixed η F h false)
  simp only [sq_abs]
  simp only [sq,mul_sub,Finset.expect_sub_distrib]
  exact (sub_eq_add_neg _ _).le.trans (add_le_add ht hf)

theorem mean {X Y : Type} [Fintype X] [Fintype Y] [SampleableType Y]
    (μ : ProbComp X) (f g : X → Y → ℝ) {ε : ℝ}
    (h : ∀ x, (𝔼 y, |f x y - g x y|) ≤ ε) :
    (𝔼 y, |expectation μ (fun x ↦ f x y) - expectation μ (fun x ↦ g x y)|) ≤ ε := by
  refine (Finset.expect_le_expect fun _ _ ↦ abs_average _ _ _).trans ?_
  rw [← exchange]
  exact (Span.mono_E μ h).trans_eq (expectation_const _ _)

end

/-! ## Concentration over the shared public matrix for an entire column array -/

section

variable {m n d r v : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "Public" => Matrix (Fin d) (Fin r) V
local notation "Seeds" => Fin m → Bits d × (Fin r → V) × (Fin r → V)
local notation "Cols" => Fin m → Fin r → V
local notation "Tmat" => Fin n → Fin d → V
local notation "Wmat" => Matrix (Fin n) (Fin m) V

noncomputable def stage (d r : ℕ) (η : ProbComp V) (F : (Fin m → Fin r → V) → Bool)
    (i : ℕ) (A : Matrix (Fin d) (Fin r) V) :=
  expectation (ProbComp.sampleIID m (coins d r η)) fun x ↦ flag (F (columns i x A) = true)

theorem step (η : ProbComp V) (F : (Cols) → Bool) (j : Fin m) {δ : ℝ}
    (hd : ∀ x : Seeds, Good η (fun Y ↦ F (replace j x Y)) δ) :
    (𝔼 A : Public, |stage d r η F (j.val+1) A - stage d r η F j.val A|) ≤
      Real.sqrt (δ+δ) := by
  have he (A : Public) (i) : stage d r η F i A =
      expectation (ProbComp.sampleIID m (coins d r η)) fun x ↦
        expectation (coins d r η) fun a ↦ flag (F (columns i (Function.update x j a) A) = true) :=
    refresh _ j _
  simp only [he,NativeBias.replace_real,NativeBias.replace_random]
  refine mean _ _ _ fun x ↦ ?_
  have hh := fixed_matrix η _ (hd x)
  simp only [gain,trial,ite_true,Bool.false_eq_true,ite_false] at hh
  exact hh

theorem transpose (η : ProbComp V) (F : (Cols) → Bool) {δ : ℝ}
    (hd : ∀ (j : Fin m) (x : Seeds), Good η (fun Y ↦ F (replace j x Y)) δ) :
    (𝔼 A : Public, |(𝔼 Y, flag (F Y = true)) -
      expectation (ProbComp.sampleIID m (coins d r η))
        (fun x ↦ flag (F (fun j ↦ NativeBias.row A (x j)) = true))|) ≤ m * Real.sqrt (δ+δ) := by
  let f := stage d r η F
  have h (i : ℕ) (hi : i ≤ m) :
      (𝔼 A, |f 0 A - f i A|) ≤ i * Real.sqrt (δ+δ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      refine le_trans (Finset.expect_le_expect fun A _ ↦ abs_sub_le _ (f i A) _) ?_
      rw [Finset.expect_add_distrib]
      refine add_le_add (ih (by omega)) ?_
      simp_rw [abs_sub_comm (f i _)]
      exact step η F ⟨i,hi⟩ (hd ⟨i,hi⟩)
  have h0 (x : Seeds) (A : Public) : columns 0 x A = (fun j ↦ (x j).2.2) := by
    funext j; simp [columns]
  have hm (x : Seeds) (A : Public) : columns m x A = (fun j ↦ NativeBias.row A (x j)) := by
    funext j; simp [columns]
  have he := h m le_rfl
  simp only [f,stage,h0,hm] at he
  rw [NativeBias.filler (d := d) η (fun y ↦ flag (F y = true))] at he
  exact he

theorem masks (ι : Fin n ↪ Fin r) (η : ProbComp V) (F : Wmat → Bool) {δ : ℝ}
    (hd : ∀ (j : Fin m) (x : Seeds),
      Good η (fun Y ↦ F (NativeBias.window ι (replace j x Y))) δ) :
    (𝔼 T : Tmat, |(𝔼 Z, flag (F Z = true)) -
      expectation (ProbComp.sampleIID m (coins d r η))
        (fun x ↦ flag (F (shortMask ι x T) = true))|) ≤ m * Real.sqrt (δ+δ) := by
  have h := transpose η (fun Y ↦ F (NativeBias.window ι Y)) hd
  simp only [NativeBias.window_eq] at h
  rw [NativeBias.window_law ι (fun Z ↦ flag (F Z = true))] at h
  rw [← NativeBias.table_law ι]
  exact h

end

/-! ## A second trial computed from the public matrix -/

section

variable {m n d r v : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "Public" => Matrix (Fin d) (Fin r) V
local notation "Seed" => Bits d × (Fin r → V) × (Fin r → V)
local notation "Raw" => BatchTranscript V d r

def extra (D R w : ℕ) := (D+1)*R*w*Affine.Lossy.Gates.rowCost D w

theorem trial_size {w : ℕ} (hv : v = 2^w) (b : Bool) (a : Seed) :
    Builds (batch v d r w)
      (pull (fun Y ↦ (Y.1,trial b Y.1 a)) (batch v d r w)) (extra d r w) := by
  apply bundle
  constructor
  · exact fun i j ↦ (input.mask i j).budget (Nat.zero_le _)
  intro j
  cases b
  · exact (constant _).budget (Nat.zero_le _)
  exact Affine.Lossy.Gates.shifted hv (binaryEmbed a.1) (fun _ ↦ a.2.1)
    (fun _ ↦ constant _) j

theorem pair_size {w t : ℕ} (hv : v = 2^w) (F : Raw → Bool)
    (hf : Builds (batch v d r w) {F} t) (b : Bool) (a : Seed) :
    Builds (batch v d r w) {pair F b a} (t+(extra d r w+t)+1) := by
  let g := fun Y : Raw ↦ (Y.1,trial b Y.1 a)
  have hh : Builds (batch v d r w) {F ∘ g} (extra d r w+t) := by
    simpa only [pull,Set.image_singleton] using! (trial_size hv b a).series (hf.subst g)
  exact combine hf hh (fun x y ↦ x && y)

end

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Mini.Remix (index_negligible)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

noncomputable def extraPoly : Polynomial ℕ :=
  let w : Polynomial ℕ := (Polynomial.X+1)^2
  let a := w*(4*w+2)
  let c := size*((0+w*(2*a))+a)+0+a
  (size+1)*(rowPolynomial+rowPolynomial)*w*c

theorem extra_eval (k : ℕ) :
    extraPoly.eval k = extra (dimension k) (count k + count k) (width k) := by
  simp only [extraPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_zero,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
  rfl

noncomputable def doubled (P : Polynomial ℕ) := P + (extraPoly + P) + 1

theorem doubled_size (k : ℕ) (d : ℕ → ℕ) (hd : d k ≤ dimension k)
    (P : Polynomial ℕ) (F : Input d k → Bool) (hf : Builds (inputs d k) {F} (P.eval k))
    (b : Bool) (a) : Builds (inputs d k) {pair F b a} ((doubled P).eval k) := by
  refine (pair_size (show modulus k = 2^width k by unfold modulus; rfl) _ hf _ _).budget ?_
  simp only [doubled,Polynomial.eval_add,Polynomial.eval_one,extra_eval]
  unfold extra Affine.Lossy.Gates.rowCost Affine.Lossy.Gates.dotCost
  gcongr

theorem small_root {ε : ℕ → ℝ} (hε : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal ((count i:ℝ) * Real.sqrt (ε i + ε i))) := by
  suffices h : negligible (fun i ↦ ENNReal.ofReal (Real.sqrt (ε i + ε i))) by
    simpa only [rowPolynomial_eval] using scaled rowPolynomial h
  apply SearchFiber.decay_of_square _ (fun i ↦ Real.sqrt_nonneg _)
  refine negligible_of_le ?_ (negligible_ofReal_add hε hε)
  intro i
  rw [Real.sq_sqrt']
  rcases le_total 0 (ε i + ε i) with hi|hi
  · rw [max_eq_left hi]
  rw [max_eq_right hi,ENNReal.ofReal_zero]
  exact bot_le

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionConcentration
