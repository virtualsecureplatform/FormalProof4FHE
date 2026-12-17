import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanDiagonalBit

/-! # The uniform comparison for the single parity test -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

open IntervalCover.Circuit.Gates.Decode (unpack)

theorem flat_small (hk : 2 ≤ k) : flat k (oddBit k f) ≤ (1/2:ℝ)^k := by
  apply le_trans _ (StoredParity.margin k hk)
  rw [flat,← Finset.univ_product_univ,Finset.expect_product]
  refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let H := fun (b : Body k) (s : Secret k) ↦
    if Point.passes k (s,A,b) s s then (1:ℝ) else 0
  have h (b : Body k) :
      (if oddBit k f (save (A,b)) then (1:ℝ) else 0) ≤ ∑ s, H b s := by
    have hn (s) (_ : s ∈ Finset.univ) : 0 ≤ H b s := by unfold H; split <;> norm_num
    by_cases hp : ∃ s, Point.passes k (s,A,b) s s = true
    · obtain ⟨s,hs⟩ := hp
      apply le_trans _ (Finset.single_le_sum hn (Finset.mem_univ s))
      simp only [H,hs,↓reduceIte]
      split <;> norm_num
    have hz : diagonalBit k f (save (A,b)) = fun _ ↦ false := by
      funext s
      unfold diagonalBit
      rw [unpack,readView_storeTranscript]
      have he : Point.passes k (origin N,A,b) s s = Point.passes k (s,A,b) s s := rfl
      rw [he,Bool.eq_false_iff.mpr (fun h ↦ hp ⟨s,h⟩)]
      rfl
    rw [oddBit,hz,sweep_zero,ite_eq_right (by decide)]
    exact Finset.sum_nonneg hn
  apply (Finset.sum_le_sum (fun b _ ↦ h b)).trans
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun s _ ↦ StoredParity.window (native k) (publicSamples k)
    (wideRadius k) (A + delta k (Point.orient k) s) s).trans ?_
  simp [Secret,Bits,count]

noncomputable def originalOrder : Order N k :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega)

theorem test_secure (hl : Hard dimension) (P : Polynomial ℕ) (O : ∀ i, View i → Bool)
    (ho : ∀ i, Builds (StoredParity.Circuit.wires i) {O i} (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal |live i (O i) - flat i (O i)|) := by
  have h := exposed_secure hl P originalOrder (fun i _ ↦ O i) (fun i _ ↦ ho i)
  simpa only [live,flat,observed,idealRate,Finset.expect_const Finset.univ_nonempty] using h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
