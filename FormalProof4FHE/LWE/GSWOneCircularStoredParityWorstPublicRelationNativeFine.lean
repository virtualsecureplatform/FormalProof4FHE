import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationNativeDigits

/-! # The native projection with finer public observations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.Fine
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

attribute [local instance] unit_modulus
local notation "W" => GSWOneCircular.weight k
variable {r : ℕ} [NeZero r] (hr : r ∣ GSWOneCircular.weight k)
local notation "U" => ZMod r
local notation "wordAt" => Disclosure.Selective.Counts.entry k

noncomputable def charge (r : ℕ) := loss k r + penalty k + penalty k

theorem charge_pos (r : ℕ) : 0 ≤ charge k r := by
  have hp : 0 ≤ penalty k := by unfold penalty; exact mul_nonneg (by positivity) (slack_pos k)
  unfold charge loss
  positivity

variable (H : Seeds k) (P : Output k → (Option (Fin (dimension k)) × Fin (count k) → ZMod (modulus k)) → Prop)

noncomputable def translated (u : Output k) :=
  expectation (key s) fun X ↦
    if P (reduceRows k H X + u) (observe k hr X) then (1:ℝ) else 0

noncomputable def independentMean :=
  expectation ($ᵗ Output k) fun y ↦ expectation (key s) fun X ↦
    if P y (observe k hr X) then (1:ℝ) else 0


theorem translate_bound (hh : Tensor.Difference.coversAll H) (u v : Output k) :
    translated k s hr H P u ≤ translated k s hr H P v + charge k r := by
  obtain ⟨D,hd,hs⟩ := lift_all k H hh (v-u)
  refine (rotation_loss k s D (fun X ↦ P (reduceRows k H X + u) (observe k hr X))).trans ?_
  rw [charge,← add_assoc]
  refine add_le_add (le_trans ?_ (add_le_add le_rfl (boundary_bound k s hr))) le_rfl
  unfold translated
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  by_cases hx : boundary k hr X
  · rw [ite_eq_left hx]
    split_ifs <;> norm_num
  rw [ite_eq_right hx,add_zero,(stable k hr D hs X hx).1,(stable k hr D hs X hx).2,map_add,hd,add_assoc,sub_add_cancel]

omit [NeZero r] in
theorem mean_translated :
    expectation ($ᵗ Output k) (translated k s hr H P) = independentMean k s hr P := by
  unfold translated independentMean
  rw [swap ($ᵗ Output k),swap ($ᵗ Output k)]
  apply congrArg (expectation _)
  funext X
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  exact Fintype.sum_equiv (Equiv.addLeft (reduceRows k H X)) _ _ fun _ ↦ rfl

theorem conditional_uniform (hh : Tensor.Difference.coversAll H) :
    |translated k s hr H P 0 - independentMean k s hr P| ≤ charge k r := by
  rw [← mean_translated k s hr H P]
  have ha := expectation_const ($ᵗ Output k) (translated k s hr H P 0)
  have hb := expectation_const ($ᵗ Output k) (charge k r)
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ?_,sub_le_iff_le_add'.mpr ?_⟩
  · rw [← ha,← hb,← expectation_add]
    exact Span.mono_E _ (translate_bound k s hr H P hh 0)
  rw [← ha,← hb,← expectation_add]
  exact Span.mono_E _ fun y ↦ translate_bound k s hr H P hh y 0
variable (D : Challenge k → Observation k → Prop)

noncomputable def joint :=
  expectation ($ᵗ Seeds k) fun H ↦ expectation (key s) fun X ↦
    if D (challenge k H X) (observe k hr X) then (1:ℝ) else 0

noncomputable def productRate :=
  expectation ($ᵗ Challenge k) fun C ↦ expectation (key s) fun X ↦
    if D C (observe k hr X) then (1:ℝ) else 0

theorem native_uniform :
    |joint k s hr D - productRate k s hr D| ≤ (charge k r + (1/2:ℝ)^k) := by
  unfold joint productRate
  rw [split_uniform]
  refine bounded_mean ($ᵗ Seeds k) _ _ Tensor.Difference.coversAll (charge_pos k r)
    (seed_exception k) ?_ ?_ ?_
  · exact fun H ↦ event_range (key s) (fun X ↦ D (challenge k H X) (observe k hr X))
  · intro H
    constructor
    · conv_lhs => rw [← expectation_const ($ᵗ Output k) (0:ℝ)]
      exact Span.mono_E _ fun y ↦ (event_range (key s)
        (fun X ↦ D (assemble k (H,y)) (observe k hr X))).1
    conv_rhs => rw [← expectation_const ($ᵗ Output k) (1:ℝ)]
    exact Span.mono_E _ fun y ↦ (event_range (key s)
      (fun X ↦ D (assemble k (H,y)) (observe k hr X))).2
  intro H hh
  simpa only [translated,independentMean,add_zero,challenge] using!
    conditional_uniform k s hr H (fun y ↦ D (assemble k (H,y))) hh

variable (F : Assisted k)

noncomputable def assistedRate :=
  expectation ($ᵗ Secret k) fun u ↦ joint k u hr (event k u F)

theorem fixing :
    ∃ a : Secret k × Observation k,
      assistedRate k hr F ≤ score k (F a.1 a.2) + (charge k r + (1/2:ℝ)^k) := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun b : Secret k × Observation k ↦ score k (F b.1 b.2)) Finset.univ_nonempty
  refine ⟨a,?_⟩
  unfold assistedRate
  rw [← expectation_const ($ᵗ Secret k) (score k (F a.1 a.2) + (charge k r + (1/2:ℝ)^k))]
  apply Span.mono_E
  intro u
  refine (sub_le_iff_le_add'.mp (abs_le.mp (native_uniform k u hr (event k u F))).2).trans ?_
  unfold productRate
  rw [swap ($ᵗ Challenge k)]
  refine add_le_add_left ?_ _
  conv_rhs => rw [← expectation_const (key u) (score k (F a.1 a.2))]
  exact Span.mono_E _ fun X ↦ ha (u,observe k hr X) (Finset.mem_univ _)


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.Fine
