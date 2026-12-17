import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodyExact

/-! # Independent uniform matrices with genuine side information -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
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

variable (p : Partition k)
local notation "coins" => ($ᵗ Padding k)
local notation "seeds" => ($ᵗ Seeds k)

theorem reverse_resample (P : Batch k → Prop) :
    (expectation (key s) fun X ↦ expectation ($ᵗ Flags k) fun u ↦
      if P (write k X u) then (1:ℝ) else 0) ≤
      (expectation (key s) fun X ↦ if P X then (1:ℝ) else 0) + slack k := by
  have ht (X : Batch k) :
      (expectation ($ᵗ Flags k) fun u ↦ if P (write k X u) then (1:ℝ) else 0) =
      (expectation ($ᵗ Flags k) fun u ↦ if P (flip k u X) then (1:ℝ) else 0) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
    exact congrArg (fun x : ℝ ↦ x / _) (Equiv.sum_comp (toggle k (flags k X))
      (fun u ↦ if P (write k X u) then (1:ℝ) else 0)).symm
  simp_rw [ht]
  rw [swap (key s)]
  conv_rhs => rw [← expectation_const ($ᵗ Flags k)
    ((expectation (key s) fun X ↦ if P X then (1:ℝ) else 0) + slack k)]
  exact Span.mono_E _ fun u ↦ permute_event k s _ (flip_inj k u) (flip_near k s u) P

variable (F : Strategy k)

noncomputable def uniformSuccess (X : Batch k) (a : Label k) :=
  expectation ($ᵗ Challenge k) fun C ↦
    if promise k s p (visible k X) a C ∧ hit k s F (visible k X) a C then (1:ℝ) else 0

noncomputable def uniformAt :=
  expectation (key s) fun X ↦ expectation ($ᵗ Label k) (uniformSuccess k s p F X)

noncomputable def uniformRate := expectation ($ᵗ Secret k) fun t ↦ uniformAt k t p F

noncomputable def mix (H : Seeds k) (A : Padding k) :=
  expectation (key s) fun X ↦ expectation ($ᵗ Flags k) fun u ↦
    if accepts k s p F H A (write k X u) then (1:ℝ) else 0

theorem mix_eq :
    (expectation seeds fun H ↦ expectation coins (mix k s p F H)) = 2 * uniformAt k s p F := by
  have hv (X : Batch k) (u : Flags k) : visible k (write k X u) = visible k X :=
    overwrite k X u _
  have ha (X : Batch k) (u : Flags k) H A : accepts k s p F H A (write k X u) =
      passed k s p X (hit k s F (visible k X)) H A u := by
    simp only [accepts,read_write,instanceOf,syndrome_write,hv,passed,target]
  unfold mix uniformAt
  simp_rw [ha,swap coins (key s)]
  rw [swap seeds (key s),← expectation_const_mul]
  exact congrArg (expectation _) (funext fun X ↦ flag_exact k s p X (hit k s F (visible k X)))

theorem compare_at : |rateAt k s p F - 2 * uniformAt k s p F| ≤ slack k := by
  rw [← mix_eq,rateAt]
  refine (abs_average _ _ _).trans ?_
  conv_rhs => rw [← expectation_const seeds (slack k)]
  apply Span.mono_E
  intro H
  refine (abs_average _ _ _).trans ?_
  conv_rhs => rw [← expectation_const coins (slack k)]
  apply Span.mono_E
  intro A
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (resample k s (accepts k s p F H A)),
    sub_le_iff_le_add'.mpr (reverse_resample k s (accepts k s p F H A))⟩

theorem compare_uniform : |rate k p F - 2 * uniformRate k p F| ≤ slack k := by
  rw [rate,uniformRate,← expectation_const_mul]
  refine (abs_average _ _ _).trans ?_
  conv_rhs => rw [← expectation_const ($ᵗ Secret k) (slack k)]
  exact Span.mono_E _ fun t ↦ compare_at k t p F


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
