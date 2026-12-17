import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodySolver

/-! # A bound on lists containing the original public errors, even with the syndrome -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

open ErrorBits (parity parity_val)
local notation "vec" => Fin pub → R

abbrev Candidates := Batch k → Challenge k → Finset (Fin (publicSamples k) → ZMod (modulus k))

variable (D : Candidates k) (L : ℕ)

theorem injective (X : Batch k) :
    Function.Injective (fun u ↦ errors k s (write k X u)) := by
  intro u v h
  funext j
  have he := congrFun h j
  change (write k X u).2 (row j) - (binaryEmbed s ᵥ* X.1) (row j) =
    (write k X v).2 (row j) - (binaryEmbed s ᵥ* X.1) (row j) at he
  rw [sub_left_inj] at he
  exact (congrFun (read_write k X u).symm j).trans
    ((congrArg (bit k) he).trans (congrFun (read_write k X v) j))

def listed (X : Batch k) (H : Seeds k) (A : Padding k) :=
  errors k s X ∈ D (visible k X) (instanceOf k s X H A)

theorem count_flags (h : ∀ X C, (D X C).card ≤ L) (X : Batch k) (H : Seeds k) (A : Padding k) :
    (Finset.univ.filter fun u ↦ listed k s D (write k X u) H A).card ≤
      (modulus k)^N * L := by
  let sets := fun y : V ↦ D (visible k X) (assemble k (H,A,y))
  refine le_trans (b := (Finset.univ.biUnion sets).card) ?_ ?_
  · apply Finset.card_le_card_of_injOn (fun u ↦ errors k s (write k X u))
    · intro u hu
      have ht := (Finset.mem_filter.mp hu).2
      unfold listed visible instanceOf at ht
      rw [overwrite] at ht
      exact Finset.mem_biUnion.mpr ⟨syndrome k s (write k X u) H,Finset.mem_univ _,ht⟩
    exact (injective k s X).injOn
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum
    (g := fun _ ↦ L) (fun y _ ↦ h _ _)).trans ?_)
  simp


def capacity := 2 ^ (scale k ^ 2 + k + 1)

theorem volume :
    (modulus k)^N * capacity k * 2^k = 2^pub := by
  unfold modulus capacity publicSamples GSWQuadraticPreimageParameters.growth
  rw [← pow_mul,← pow_add,← pow_add]
  congr 1
  ring

theorem list_bound (h : ∀ X C, (D X C).card ≤ capacity k) (H : Seeds k) (A : Padding k) :
    (expectation (key s) fun X ↦ if listed k s D X H A then (1:ℝ) else 0) ≤
      (1/2:ℝ)^k + slack k := by
  refine (resample k s (fun X ↦ listed k s D X H A)).trans (add_le_add_left ?_ _)
  conv_rhs => rw [← expectation_const (key s) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro X
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have he : Fintype.card (Flags k) = 2^pub := by simp [Flags]
  rw [he]
  exact_mod_cast (Nat.mul_le_mul_right (2^k) (count_flags k s D _ h X H A)).trans_eq (volume k)

theorem lists_small (S : ∀ n, Secret n) (F : ∀ n, Candidates n)
    (h : ∀ n X C, (F n X C).card ≤ capacity n)
    (H : ∀ n, Seeds n) (A : ∀ n, Padding n) :
    negligible (fun n ↦ ENNReal.ofReal (expectation
      (fixedRealView (p := publicSamples n) (native n) (fresh n) (S n))
      fun X ↦ if listed n (S n) (F n) X (H n) (A n) then (1:ℝ) else 0)) :=
  negligible_of_le (fun n ↦ ENNReal.ofReal_le_ofReal (list_bound n _ _ (h n) _ _))
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible slack_small)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit
