import FormalProof4FHE.LWE.GSWOneCircularTangentCalls

/-! # Fair-bit generation of the inputs to the stored-key observer -/

open OracleComp
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Fair
open BoundedUniform Recycle Restriction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters GSWStoredSecurityView

theorem iid {α : Type} {P : ProbComp α} {b : ℕ} (hp : CoinBound P b) (m : ℕ) :
    CoinBound (ProbComp.sampleIID m P) (m*b) := by
  induction m with
  | zero => exact coinBound_pure _ _
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm (m*b)]
    unfold ProbComp.sampleIID at *
    simp only [Fin.mOfFn]
    refine coinBound_bind hp fun x ↦ ?_
    exact coinBound_bind (second := 0) ih fun _ ↦ coinBound_pure _ _

theorem uniform_iid {α : Type} [Fintype α] [SampleableType α] {P : ProbComp α}
    (hp : evalDist P = evalDist ($ᵗ α)) (m : ℕ) :
    evalDist (ProbComp.sampleIID m P) = evalDist ($ᵗ (Fin m → α)) := by
  rw [← FiniteProduct.evalDist_sampleIID_uniform]
  exact FiniteProduct.evalDist_fin_mOfFn_congr _ _ _ fun _ ↦ hp

def bit : ProbComp Bool := (fun x : Fin 2 ↦ decide (x = 1)) <$> $[0..1]

theorem bit_bound : CoinBound bit 1 := by
  apply coinBound_map
  simp [CoinBound, ProbComp.uniformFin_def]

theorem bit_law : evalDist bit = evalDist ($ᵗ Bool) := by
  have he : evalDist ($[0..1] : ProbComp (Fin 2)) = evalDist ($ᵗ Fin 2) := by
    apply evalDist_ext
    intro x
    norm_num [probOutput_uniformSample]
  unfold bit
  rw [evalDist_map, he, ← evalDist_map]
  apply evalDist_map_bijective_uniform_cross
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro b
    cases b
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

def matrix (r m : ℕ) : ProbComp (Coins r m) :=
  ProbComp.sampleIID m (ProbComp.sampleIID r bit)

theorem matrix_law (r m : ℕ) :
    evalDist (matrix r m) = evalDist ($ᵗ Coins r m) :=
  uniform_iid (uniform_iid bit_law r) m

theorem matrix_bound (r m : ℕ) : CoinBound (matrix r m) (m*r) := by
  simpa only [Nat.mul_one, matrix, Coins] using iid (iid bit_bound r) m

variable (k : ℕ)
local notation "N" => Nat.choose (dimension k) 2
local notation "Raw" => BatchTranscript (ZMod (modulus k)) (dimension k) (count k)
local notation "Input" => BatchTranscript (ZMod (modulus k)) (dimension k) (Nat.choose (dimension k) 2)
local notation "View" => StoredView (native k) (dimension k) (publicSamples k)
local notation "C" => Core.compiler (Slot.full k) (cutoff k) (native k) (publicSamples k)

def noiseBits := retries k * (cutoff k + scale k + 2)

theorem fresh_bits : CoinBound (fresh k) (noiseBits k) := by
  unfold fresh wideRadius weight radius
  rw [← pow_add]
  exact UniformInterval.coinBound_exponential_sample _ _ _

theorem flood_bits (X : Raw) :
    CoinBound (NoiseFlooding.flood (fresh k) X) (count k * noiseBits k) := by
  unfold NoiseFlooding.flood
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    coinBound_map (fun f ↦ (X.1, X.2 + f)) (iid (fresh_bits k) (count k))

def generate (X : Input) : ProbComp Raw := do
  let c ← matrix N (count k)
  assemble C (wideRadius k) (retries k) X (recycle X c)

theorem generate_law (X : Input) :
    evalDist (generate k X) = evalDist (Recycle.generate C (wideRadius k) (retries k) X) :=
  by
    unfold generate Recycle.generate
    rw [evalDist_bind, matrix_law, ← evalDist_bind]

theorem generate_bound (X : Input) :
    CoinBound (generate k X) (count k * (N + noiseBits k)) := by
  rw [Nat.mul_add]
  exact coinBound_bind (matrix_bound _ _) fun _ ↦ flood_bits k _

theorem unique_bind {α β : Type} (P : ProbComp α) (x : α) (hx : ∀ y, y = x)
    (F : α → ProbComp β) : evalDist (P >>= F) = evalDist (F x) := by
  have he : F = fun _ ↦ F x := funext fun y ↦ congrArg F (hx y)
  conv_lhs => rw [he]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

def store (X : Raw) : View :=
  storeTranscript (native k)
    (extend (Slot.full k) (native k) (publicSamples k) (fun _ ↦ false) 0 X)

theorem reduced (D : ViewObserver k) (X : Raw) :
    evalDist (Restriction.reduce (Slot.full k) (native k) (publicSamples k) D X) =
      evalDist (D (store k X)) := by
  have hb (b : Fin (dimension k - dimension k) → Bool) : b = fun _ ↦ false := by
    funext i
    have := i.isLt
    omega
  have hm (A : Masks (modulus k) (dimension k - dimension k) (count k)) : A = 0 := by
    funext i
    have := i.isLt
    omega
  unfold Restriction.reduce
  rw [unique_bind _ _ hb, unique_bind _ _ hm]
  rfl

def realInput (X : Input) : ProbComp View := store k <$> generate k X

def zeroInput (X : Raw) : ProbComp View :=
  storeTranscript (native k) <$> NoiseFlooding.flood (fresh k) X

theorem real_law (D : ViewObserver k) (X : Input) :
    evalDist (realInput k X >>= D) = evalDist (Calls.compiled k D X) := by
  simp only [realInput, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind, Calls.compiled, Core.test]
  rw [evalDist_bind, generate_law, ← evalDist_bind]
  exact evalDist_bind_congr' _ fun Y ↦ (reduced k D Y).symm

theorem zero_law (D : ViewObserver k) (X : Raw) :
    evalDist (zeroInput k X >>= D) = evalDist (Calls.zeroTest k D X) := by
  simp only [zeroInput, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind, Calls.zeroTest, NoiseFlooding.reduction]
  rfl

noncomputable def budget : Polynomial ℕ :=
  let t := Polynomial.X + 1
  rowPolynomial * ((2*t^5)^2 + t^2 * (t^2 + t + 2))

theorem budget_le : count k * (N + noiseBits k) ≤ budget.eval k := by
  have hd : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have ht : N ≤ dimension k ^ 2 := Nat.choose_le_pow _ _
  have he : budget.eval k = count k * ((dimension k)^2 +
      scale k ^ 2 * (scale k ^ 2 + scale k + 2)) := by
    simp only [budget, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one, rowPolynomial_eval]
    unfold count
    conv_rhs => arg 2; rw [hd]
    rfl
  rw [he]
  unfold noiseBits retries cutoff
  gcongr
  exact Nat.sub_le _ _

theorem real_bound (X : Input) : CoinBound (realInput k X) (budget.eval k) :=
  (coinBound_map _ (generate_bound k X)).mono (budget_le k)

theorem zero_bound (X : Raw) : CoinBound (zeroInput k X) (budget.eval k) :=
  (coinBound_map _ (flood_bits k X)).mono
    ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (budget_le k))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Fair
