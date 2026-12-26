import FormalProof4FHE.LWE.GSWOneCircularNativeSpreadRows

/-! # Finite security comparison for secrets with a distance bound -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpread
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open Amplify (swapE pure_flag)
open NativeExtend (medium)

/-! ## Two matrix comparisons and a projected response -/

section

variable {n d m v : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "AUX" => Fin d → ZMod v
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod v)
local notation "Body" => Fin m → ZMod v
local notation "Err" => Fin n → Fin m → ZMod v
local notation "Seed" => Fin d → Bits n
local notation "Coins" => Fin n → Bits d × (Fin m → ZMod v) × (Fin m → ZMod v)
local notation "Samples" => BatchTranscript (ZMod v) d m
local notation "words" => Bits n
local notation "matrixErr" f:arg => ProbComp.sampleIID n (ProbComp.sampleIID m f)

local notation "Observer" => Matrix (Fin n) (Fin m) (ZMod v) → (Fin m → ZMod v) → Bool
local notation "Choice" => Option (Bits n)

theorem finite_swap {α β : Type} [Fintype α] [Fintype β] (P : ProbComp α) (F : α → β → ℝ) :
    (expectation P fun x ↦ 𝔼 y, F x y) = 𝔼 y, expectation P fun x ↦ F x y := by
  simp only [expectation,Finset.expect_sum_comm,Finset.mul_expect]

def output (s : Choice) (A : Mask) (z : Body) := s.elim z (fun x ↦ binaryEmbed x ᵥ* A)

noncomputable def branch (F : Observer) (s : Choice) (A : Mask) :=
  𝔼 z, flag (F A (output s A z) = true)

noncomputable def start (F : Observer) (s : Choice) := 𝔼 A, branch F s A

noncomputable def moved (d : ℕ) (η : ProbComp V) (F : Observer) (s : Choice) :=
  expectation (matrixErr η) fun E ↦
    𝔼 C : Fin d → Bits n, 𝔼 H, branch F s (matrix C E H)

noncomputable def usingKey (d : ℕ) (η : ProbComp V) (F : Observer) (s : words) :=
  expectation (matrixErr η) fun E ↦ 𝔼 C : Fin d → Bits n, actual η F E C s

theorem branch_some (F : Observer) (s : words) (A : Mask) :
    branch F (some s) A = flag (F A (binaryEmbed s ᵥ* A) = true) := by
  simp only [branch,output,Option.elim_some,Finset.expect_const Finset.univ_nonempty]

def simulate (F : Observer) (s : Choice) (z : Body) (j : Fin n) (x : Coins) (Y : Samples) :=
  let A := Matrix.of (NativeBias.replace j x Y)
  F A (output s A z)

theorem move_bound (η : ProbComp V) (F : Observer) (s : Choice) {δ : ℝ}
    (h : ∀ (z : Body) (j : Fin n) (x : Coins),
      (𝔼 u, cost η (simulate F s z j x) (binaryEmbed u)) ≤ δ) :
    |start F s - moved d η F s| ≤ n * δ := by
  unfold start moved branch
  rw [Finset.expect_comm]
  have he (E : Err) :
      (𝔼 C : Seed, 𝔼 H, 𝔼 z, flag (F (matrix C E H) (output s (matrix C E H) z) = true)) =
        𝔼 z, 𝔼 C : Seed, 𝔼 H, flag (F (matrix C E H) (output s (matrix C E H) z) = true) := by
    conv_rhs => rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro C _
    rw [Finset.expect_comm]
  simp_rw [he]
  rw [exchange]
  refine uniform_average _ _ fun z ↦ ?_
  exact mask_bound η (fun A ↦ F A (output s A z)) (fun j x ↦
    (advantage_le η (simulate F s z j x)).trans (h z j x))

theorem response_bound {I : Type} [Fintype I] (X : I → Bits n) (η : ProbComp V)
    (F : Observer) {δ : ℝ} (he : 0 ≤ δ)
    (h : ∀ (E : Err) (C : Seed) (a : AUX),
      (𝔼 u, cost η (shifted (embed F E C) a) (binaryEmbed u)) ≤ δ) :
    (𝔼 i, |usingKey d η F (X i) - moved d η F none|) ≤ charge X d δ := by
  unfold usingKey moved
  refine (Finset.expect_le_expect fun i _ ↦ NativeAux.abs_average _ _ _).trans ?_
  rw [← finite_swap]
  refine (Span.mono_E _ ?_).trans_eq (expectation_const _ _)
  intro E
  have hb (i : I) :
      |(𝔼 C : Seed, actual η F E C (X i)) - (𝔼 C : Seed, fair F E C)| ≤
      𝔼 C : Seed, |actual η F E C (X i) - fair F E C| := by
    rw [← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  refine (Finset.expect_le_expect fun i _ ↦ hb i).trans ?_
  rw [Finset.expect_comm]
  exact response X η F E he (h E)

end

/-! ## A finite comparison for observers stable under the matrix error -/

section

variable {n d m v : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "Body" => Fin m → ZMod v
local notation "Err" => Fin n → Fin m → ZMod v
local notation "words" => Bits n
local notation "noise" f:arg => ProbComp.sampleIID m f
local notation "matrixErr" f:arg => ProbComp.sampleIID n (ProbComp.sampleIID m f)

local notation "Choice" => Option (Bits n)

variable {Ω : Type} [Fintype Ω] (μ : ProbComp Ω)
  (F : Ω → Matrix (Fin n) (Fin m) (ZMod v) → (Fin m → ZMod v) → Bool)

def Stable (d : ℕ) (η : ProbComp V) (L : ℝ) :=
  ∀ E ∈ support (matrixErr η), ∀ (C : Fin d → Bits n) (H : Matrix (Fin d) (Fin m) V)
    (s : words), ∀ e ∈ support (noise η),
      |expectation μ (fun y ↦ flag (F y (matrix C E H) (binaryEmbed s ᵥ* matrix C E H) = true)) -
       expectation μ (fun y ↦ flag (F y (matrix C E H) (project s C ᵥ* H + e) = true))| ≤ L

theorem smooth (d : ℕ) (η : ProbComp V) (s : words) {L : ℝ} (hl : Stable μ F d η L) :
    |expectation μ (fun y ↦ moved d η (F y) (some s)) -
     expectation μ (fun y ↦ usingKey d η (F y) s)| ≤ L := by
  unfold moved usingKey
  rw [swapE μ,swapE μ]
  refine iid_average _ _ _ fun E hE ↦ ?_
  simp only [actual,fixed,embed,branch_some,finite_swap μ]
  refine uniform_average _ _ fun C ↦ uniform_average _ _ fun H ↦ ?_
  rw [swapE μ]
  let g (_ : Body) := expectation μ (fun y ↦
    flag (F y (matrix C E H) (binaryEmbed s ᵥ* matrix C E H) = true))
  have hh := iid_average (noise η) g (fun e ↦
    expectation μ (fun y ↦ flag (F y (matrix C E H) (project s C ᵥ* H + e) = true)))
    (hl E hE C H s)
  simpa only [g,expectation_const] using hh

noncomputable def risk (s : words) :=
  |expectation μ (fun y ↦ start (F y) (some s)) - expectation μ (fun y ↦ start (F y) none)|

theorem comparison {I : Type} [Fintype I] [Nonempty I] (X : I → Bits n)
    (d : ℕ) (η : ProbComp V) {L δ : ℝ} (he : 0 ≤ δ) (hl : Stable μ F d η L)
    (hm : ∀ y (s : Choice) z j (x : Fin n → Bits d × (Body) × (Body)),
      (𝔼 u, cost η (simulate (F y) s z j x) (binaryEmbed u)) ≤ δ)
    (hr : ∀ y (E : Err) (C : Fin d → Bits n) (a : Fin d → V),
      (𝔼 u, cost η (shifted (embed (F y) E C) a) (binaryEmbed u)) ≤ δ) :
    (𝔼 i, risk μ F (X i)) ≤ 2 * n * δ + L + charge X d δ := by
  let a s := expectation μ (fun y ↦ start (F y) s)
  let b s := expectation μ (fun y ↦ moved d η (F y) s)
  let c s := expectation μ (fun y ↦ usingKey d η (F y) s)
  have hx (s : Choice) : |a s - b s| ≤ n * δ :=
    iid_average _ _ _ fun y _ ↦ move_bound η (F y) s (hm y s)
  have hd (s : words) : risk μ F s ≤ 2 * n * δ + L + |c s - b none| := by
    change |a (some s) - a none| ≤ _
    have h₁ : |b (some s) - c s| ≤ L := smooth μ F d η s hl
    have h₂ := hx (some s)
    have h₃ := hx none
    linarith only [abs_sub_le (a (some s)) (b (some s)) (a none),
      abs_sub_le (b (some s)) (c s) (a none),abs_sub_le (c s) (b none) (a none),
      abs_sub_comm (a none) (b none),h₁,h₂,h₃]
  refine (Finset.expect_le_expect fun i _ ↦ hd (X i)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  apply add_le_add le_rfl
  refine (Finset.expect_le_expect fun _ _ ↦ NativeAux.abs_average _ _ _).trans ?_
  rw [← finite_swap]
  exact (Span.mono_E _ (fun y ↦ response_bound X η (F y) he (hr y))).trans_eq
    (expectation_const _ _)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpread
