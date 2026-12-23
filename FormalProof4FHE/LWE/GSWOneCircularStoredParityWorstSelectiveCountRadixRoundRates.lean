import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixRoundGates

/-! # Dyadic noise for the reduced key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S

open Correction.Affine.Rigidity.Public.Rows (narrowBox collisions count_bound enough Close)
open TFHE.NoiseBounds
local notation "Rad" => radius k

variable (g : RadixGuess k)

local notation "J" => (2 * radius k)
local notation "Z" => ZMod (2 * radius k)
local notation "U" => (Fin M → Z)
local notation "V" => (Fin M → Fin W)
local notation "wide" => wideRadius k
local notation "idealNoise" => ProbComp.sampleIID M (UniformInterval.draw (modulus k) wide)
local notation "cost₀" => GSWOneCircular.overhead M k

attribute [local instance] unit_modulus
open Correction.Affine.Rigidity.Public (swap)


variable (i : Fin (dimension k)) (z : Fin (count k) → ZMod (2 * radius k))

local notation "secrets" => ($ᵗ Secret k)
local notation "masks" => ($ᵗ (A₀))

noncomputable def recovers (X : SmallBatch) :=
  @ite ℝ (g X = s) (Classical.propDecidable _) 1 0

noncomputable def gridRate :=
  expectation masks fun A ↦ recovers k s g (roundedKey k s A)

noncomputable def dyadicRate :=
  expectation (dyadicKey k s) (recovers k s g)

noncomputable def gridWins := expectation secrets fun t ↦ gridRate k t g
noncomputable def dyadicWins := expectation secrets fun t ↦ dyadicRate k t g


theorem grid_range : gridRate k s g ∈ Set.Icc (0:ℝ) 1 :=
  event_range masks (fun A ↦ g (roundedKey k s A) = s)

theorem dyadic_range : dyadicRate k s g ∈ Set.Icc (0:ℝ) 1 :=
  event_range (dyadicKey k s) (fun X ↦ g X = s)

theorem dyadic_close : |smallWins k g - dyadicWins k g| ≤ cost₀ := by
  unfold smallWins dyadicWins
  refine (abs_average _ _ _).trans ?_
  conv_rhs => rw [← expectation_const secrets cost₀]
  apply Span.mono_E
  intro a
  exact dyadic_distance k a (fun X ↦ g X = a)

theorem dim_large : k+1 ≤ N := by
  have h := depth_le k
  unfold depth scale at h
  nlinarith

theorem nonzero_average (p : Secret k → ℝ) (q : Fin N → Secret k → ℝ)
    (hp : ∀ t, p t ≤ 1) (hq : ∀ j t, 0 ≤ q j t)
    (h : ∀ t j, t j = true → p t ≤ q j t) :
    ∃ j, expectation secrets p ≤ (1/2:ℝ)^k + (N:ℝ)*expectation secrets (q j) := by
  have hn := dim_large k
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun l ↦ expectation secrets (q l)) Finset.univ_nonempty
  let O : Secret k := fun _ ↦ false
  let a := fun t : Secret k ↦ if t = O then (1:ℝ) else 0
  have ha : expectation secrets a ≤ (1/2:ℝ)^k := by
    rw [SquaredBias.expectation_uniform_eq_sum_div]
    simp only [a,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Secret,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hb : (∑ l, expectation secrets (q l)) ≤ (N:ℝ) * expectation secrets (q j) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum hj
  refine ⟨j,le_trans ?_ (add_le_add ha hb)⟩
  rw [← Span.sum_E,← expectation_add]
  apply Span.mono_E
  intro t
  by_cases ht : t = O
  · rw [show a t = 1 from ite_eq_left ht]
    exact (hp t).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ hq u t))
  obtain ⟨u,hu⟩ := Function.ne_iff.mp ht
  have hh : t u = true := Bool.eq_true_of_not_eq_false hu
  rw [show a t = 0 from ite_eq_right ht,zero_add]
  exact (h t u hh).trans (Finset.single_le_sum (fun l _ ↦ hq l t) (Finset.mem_univ u))

theorem grid_from_noisy (hk : 1 ≤ k) :
    ∃ j : Fin N, gridWins k g ≤ (1/2:ℝ)^k + (N:ℝ)*dyadicWins k (g ∘ undither k j) := by
  refine nonzero_average k (fun t ↦ gridRate k t g)
    (fun j t ↦ dyadicRate k t (g ∘ undither k j))
    (fun t ↦ (grid_range k t g).2) (fun _ t ↦ (dyadic_range k t _).1) ?_
  intro t j hj
  exact (undither_law k t j hk hj (recovers k t g)).symm.le

theorem noisy_from_grid (hk : 1 ≤ k) :
    ∃ (j : Fin N) (a : U), dyadicWins k g ≤
      (1/2:ℝ)^k + (N:ℝ)*gridWins k (g ∘ dither k j a) := by
  let q := fun (j : Fin N) (t : Secret k) ↦ expectation ($ᵗ U)
    fun a ↦ gridRate k t (g ∘ dither k j a)
  have hq (j t) : 0 ≤ q j t := by
    conv_lhs => rw [← expectation_const ($ᵗ U) (0:ℝ)]
    exact Span.mono_E _ fun _ ↦ (grid_range k t _).1
  obtain ⟨j,hj⟩ := nonzero_average k (fun t ↦ dyadicRate k t g) q
    (fun t ↦ (dyadic_range k t g).2) hq
    (fun t j hj ↦ (dither_law k t j hk hj (recovers k t g)).symm.le)
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun a ↦ gridWins k (g ∘ dither k j a)) Finset.univ_nonempty
  refine ⟨j,a,hj.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
  unfold q
  rw [swap secrets,← expectation_const ($ᵗ U) (gridWins k (g ∘ dither k j a))]
  exact Span.mono_E _ fun b ↦ ha b (Finset.mem_univ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
