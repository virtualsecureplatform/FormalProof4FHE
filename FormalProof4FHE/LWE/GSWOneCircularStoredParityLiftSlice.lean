import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftBitGame

/-! # Isolating intersections of secret overlap conditions by mask translations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k

abbrev Signal (j : ℕ) := Secret j → Body j

structure Equation (j : ℕ) where
  row : Fin (dimension j) → ZMod (modulus j)
  rhs : ZMod (modulus j)

def value (a : Equation k) (s : Secret k) : R :=
  binaryEmbed s ⬝ᵥ a.row - a.rhs

def Admissible (a : Equation k) : Prop :=
  ∀ s, value k a s ≠ 0 → value k a s ∣ W

def line (a : Equation k) (y : Body k) : Batch k :=
  (-Matrix.of (fun i j ↦ y j * a.row i), -(a.rhs • y))

def phase (z : Batch k) (s : Secret k) : Body k :=
  z.2 - binaryEmbed s ᵥ* z.1

theorem phase_line (a : Equation k) (y : Body k) (s : Secret k) :
    phase k (line k a y) s = value k a s • y := by
  have h : binaryEmbed s ᵥ* (Matrix.of fun i j ↦ y j * a.row i) =
      (binaryEmbed s ⬝ᵥ a.row) • y := by
    funext j
    change binaryEmbed s ⬝ᵥ (y j • a.row) = _ * y j
    rw [dotProduct_smul,smul_eq_mul,mul_comm]
  rw [phase,line,value]
  simp only [vecMul_neg,h,sub_smul]
  abel

theorem phase_add (z w : Batch k) (s : Secret k) :
    phase k (z+w) s = phase k z s + phase k w s := by
  simp only [phase,Prod.fst_add,Prod.snd_add,vecMul_add]
  abel

variable (D : Batch k → ℝ) (φ : Signal k)

theorem translated_center (z : Batch k) (s : Secret k) :
    centered k φ (fun X ↦ D (X + z)) s =
      centered k (φ + phase k z) D s := by
  rw [centered,mean_add,centered]
  refine congrArg (· - _) ?_
  apply congrArg (expectation _)
  funext e
  rw [atSecret,atSecret,SquaredBias.expectation_uniform_eq_sum_div,
    SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  refine Fintype.sum_equiv (Equiv.addRight z.1) _ _ fun A ↦ ?_
  cases z
  simp only [Equiv.coe_addRight,Prod.mk_add_mk,vecMul_add,Pi.add_apply,phase]
  congr 2
  abel

noncomputable def response (s : Secret k) (z : Batch k) :=
  centered k (φ + phase k z) D s

noncomputable def signalPart (s : Secret k) (z : Batch k) :=
  response k D φ s z -
    expectation ($ᵗ Body k) (fun u ↦ response k D φ s (z + (0,W • u)))

theorem same_phase (s : Secret k) (z w : Batch k) (h : phase k z s = phase k w s) :
    response k D φ s z = response k D φ s w := by
  simp only [response,centered,Pi.add_apply,h]

theorem mask (s : Secret k) (z : Batch k) (a : Equation k) (ha : Admissible k a) :
    (expectation ($ᵗ Body k) fun y ↦ signalPart k D φ s (z + line k a y)) =
      if value k a s = 0 then signalPart k D φ s z else 0 := by
  unfold signalPart
  rw [SquaredBias.expectation_sub]
  split
  next h =>
    have he (y : Body k) : response k D φ s (z + line k a y) = response k D φ s z :=
      same_phase k D φ s _ _ (by rw [phase_add,phase_line,h,zero_smul,add_zero])
    have hf (y u : Body k) :
        response k D φ s (z + line k a y + (0,W • u)) = response k D φ s (z + (0,W • u)) :=
      same_phase k D φ s _ _ (by rw [phase_add,phase_add k z,phase_line,h,zero_smul,add_zero,
        phase_add])
    simp only [he,hf,expectation_const]
  next h =>
    obtain ⟨c,hc⟩ := ha s h
    rw [Public.swap,sub_eq_zero]
    conv_lhs => rw [← expectation_const ($ᵗ Body k)
      (expectation ($ᵗ Body k) fun y ↦ response k D φ s (z + line k a y))]
    apply congrArg (expectation _)
    funext u
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
    refine congrArg (fun x : ℝ ↦ x / _) ?_
    symm
    refine Fintype.sum_equiv (Equiv.addRight (c • u)) _ _ fun y ↦ ?_
    apply same_phase
    rw [phase_add,phase_add k z,phase_line,phase_add k z,phase_line]
    simp only [phase,vecMul_zero,sub_zero,Equiv.coe_addRight,smul_add,smul_smul,← hc,add_assoc]

def Holds (L : List (Equation k)) (s : Secret k) : Prop :=
  ∀ a ∈ L, value k a s = 0

noncomputable def restricted (L : List (Equation k)) (z : Batch k) :=
  expectation ($ᵗ Secret k) fun s ↦ if Holds k L s then signalPart k D φ s z else 0

theorem step (L : List (Equation k)) (a : Equation k) (ha : Admissible k a) (z : Batch k) :
    restricted k D φ (a :: L) z =
      expectation ($ᵗ Body k) (fun y ↦ restricted k D φ L (z + line k a y)) := by
  unfold restricted
  conv_rhs => rw [Public.swap]
  apply congrArg (expectation _)
  funext s
  have he : Holds k (a :: L) s ↔ value k a s = 0 ∧ Holds k L s := by simp [Holds]
  by_cases h : Holds k L s
  · simp only [he,h,and_true,↓reduceIte,mask k D φ s z a ha]
  simp only [he,h,and_false,↓reduceIte,expectation_const]

theorem intersection {ε : ℝ}
    (h : ∀ z, |restricted k D φ [] z| ≤ ε)
    (L : List (Equation k)) (hl : ∀ a ∈ L, Admissible k a) (z : Batch k) :
    |restricted k D φ L z| ≤ ε := by
  induction L generalizing z with
  | nil => exact h z
  | cons a L ih =>
    rw [step k D φ L a (hl a (by simp))]
    exact bounded _ _ fun y ↦ ih (fun b hb ↦ hl b (by simp [hb])) _

def overlap (u : Secret k) (j : Fin (N+1)) : Equation k :=
  ⟨binaryEmbed u,j.val⟩

theorem admissible_overlap (hk : 7 ≤ k) (u : Secret k) (j : Fin (N+1)) :
    Admissible k (overlap k u j) := by
  intro s
  simp only [value,overlap,Query.inner]
  intro h
  change ((Overlap.count s u).val : R) - j.val ≠ 0 at h
  refine Overlap.wrong _ (q := modulus k) (r := scale k ^ 2) (by simp [modulus]) (Overlap.room k hk) (Overlap.count s u) j ?_
  intro he
  exact h (by rw [he,sub_self])

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
