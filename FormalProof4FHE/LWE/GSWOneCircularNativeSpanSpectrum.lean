import FormalProof4FHE.LWE.GSWOneCircularNativeSpanRank
import FormalProof4FHE.LWE.GSWOneCircularSwitchSpectrum

/-! # Weighted Walsh projections on the GSW message coordinates -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open Switch.Slice (coefficient inversion)
variable {n : ℕ}

theorem walsh_swap (s t : Bits n) : Parity.walsh s t = Parity.walsh t s := by
  unfold Parity.walsh
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [Bool.and_comm]

theorem walsh_sq (s t : Bits n) : (Parity.walsh s t : ℝ)^2 = 1 := by
  rcases Parity.unit s t with h|h <;> norm_num [h]

/-- Each message may use a different real multiplier for every frequency. -/
noncomputable def weightKernel (w : Bits n → Bits n → ℝ) (s t : Bits n) :=
  (∑ z, (Parity.walsh t z : ℝ) * (w s z * Parity.walsh z s)) / (Fintype.card (Bits n) : ℝ)

theorem weightKernel_mass (w : Bits n → Bits n → ℝ) :
    mass (weightKernel w) = 𝔼 s, ∑ z, (w s z)^2 := by
  rw [mass,Fintype.expect_eq_sum_div_card,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  rw [show (∑ t, (weightKernel w s t)^2) = _ from
    SearchFiber.parseval (fun z ↦ w s z * Parity.walsh z s)]
  simp only [mul_pow,walsh_sq,mul_one]

theorem weightKernel_apply (w : Bits n → Bits n → ℝ) (s : Bits n) (F : Bits n → ℝ) :
    applyRow (weightKernel w) s F =
      ∑ z, w s z * Parity.walsh z s * coefficient F z := by
  simp only [applyRow,weightKernel,coefficient,Fintype.expect_eq_sum_div_card,
    div_mul_eq_mul_div,mul_div_assoc',Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro t _
  rw [walsh_swap t z]
  ring

noncomputable def projection (Z : Bits n → Finset (Bits n)) :=
  weightKernel (fun s z ↦ if z ∈ Z s then 1 else 0)

noncomputable def partialScore (Z : Finset (Bits n)) (s : Bits n) (F : Bits n → ℝ) :=
  ∑ z ∈ Z, (Parity.walsh z s : ℝ) * coefficient F z

theorem projection_mass (Z : Bits n → Finset (Bits n)) :
    mass (projection Z) = 𝔼 s, ((Z s).card : ℝ) := by
  rw [projection,weightKernel_mass]
  apply Finset.expect_congr rfl
  intro s _
  simp [ite_pow]

theorem projection_apply (Z : Bits n → Finset (Bits n)) (s : Bits n) (F : Bits n → ℝ) :
    applyRow (projection Z) s F = partialScore (Z s) s F := by
  rw [projection,weightKernel_apply]
  simp [partialScore,ite_mul]

theorem projection_residual (Z : Bits n → Finset (Bits n)) (s : Bits n) (F : Bits n → ℝ) :
    F s - applyRow (projection Z) s F = partialScore (Z s)ᶜ s F := by
  rw [projection_apply,sub_eq_iff_eq_add',partialScore,partialScore,Finset.sum_add_sum_compl,
    Switch.Slice.inversion]

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "cardI" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Kernel" => Bits (dimension k) → Bits (dimension k) → ℝ

open Switch.Slice (coefficient)
local notation "Sets" => Bits (dimension k) → Finset (Bits (dimension k))

/-- Signed contribution of a collection of message frequencies to the diagonal. -/
noncomputable def contribution (d : offer) (Z : Sets) :=
  if hk : atRoot k ≤ k then |𝔼 s, partialScore (Z s) s (center k hk d s)| else 0

theorem contribution_eq (d : offer) (Z : Sets) :
    contribution k d Z = remainder k d (projection fun s ↦ (Z s)ᶜ) := by
  unfold contribution remainder
  split
  · simp only [projection_residual,compl_compl]
  · rfl

theorem iff_contribution (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (Z : ∀ i, Bits (dimension i) → Finset (Bits (dimension i)))
    (h : ∀ᶠ i in atTop, (𝔼 s, (((Z i s)ᶜ).card : ℝ)) ≤ NativeHints.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (contribution i (d i) (Z i))) := by
  simp_rw [contribution_eq]
  exact iff_remainder hl P d hd (fun i ↦ projection fun s ↦ (Z i s)ᶜ)
    (by simp only [projection_mass]; exact h)

theorem spectrum_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ Z : Finset (Bits (dimension i)), Z.card ≤ NativeHints.budget i ∧
      ∀ X z, z ∉ Z → coefficient (response i (d i) X) z = 0) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply linear_secure hl P d hd
  filter_upwards [h] with i hi
  obtain ⟨Z,hZ,hz⟩ := hi
  refine ⟨projection fun _ ↦ Z,?_,?_⟩
  · rw [projection_mass,Finset.expect_const Finset.univ_nonempty]
    exact Nat.cast_le.mpr hZ
  intro X t
  rw [← sub_eq_zero,projection_residual]
  exact Finset.sum_eq_zero fun z h ↦ by rw [hz X z (Finset.mem_compl.mp h), mul_zero]

theorem spectrum_approx_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, ∃ Z : Bits (dimension i) → Finset (Bits (dimension i)),
      (𝔼 s, ((Z s).card : ℝ)) ≤ NativeHints.budget i ∧
      ∀ X s, |partialScore (Z s)ᶜ s (response i (d i) X)| ≤ η i) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply approximation_secure hl P d hd η hη
  filter_upwards [h] with i hi
  obtain ⟨Z,hZ,hz⟩ := hi
  refine ⟨projection Z, by rw [projection_mass]; exact hZ, ?_⟩
  intro X s
  rw [projection_residual]
  exact hz X s

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
