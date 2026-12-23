import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitPair

/-! # Security equivalence for two distinct supported matrices sharing every public row -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

noncomputable def doubleRate (G : Algorithm k) :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦
      expectation secrets fun s ↦ paired k G H C E e (counts k C s)

theorem square_step {α : Type} [Fintype α] (P : ProbComp α) {f g : α → ℝ}
    (h : ∀ x, (f x)^2 ≤ g x + g x) :
    (expectation P f)^2 ≤ expectation P g + expectation P g := by
  rw [← expectation_add]
  exact (Query.jensen P f).trans (Span.mono_E P h)

theorem double_lower (G : Algorithm k) :
    (certifiedRate k G)^2 ≤ doubleRate k G + doubleRate k G := by
  unfold certifiedRate doubleRate
  apply square_step
  intro H
  apply square_step
  intro C
  apply square_step
  intro E
  apply square_step
  intro e
  have he : mass k G H C E e =
      expectation secrets fun s ↦ denseFraction k G H C E e (counts k C s) :=
    conditional_mean k G H C E e (fun u ↦ threshold k < (witnesses k G H C E e u).card)
  rw [he]
  exact square_step secrets fun s ↦ (pair_bounds k G H C E e s).1

theorem double_upper (G : Algorithm k) :
    doubleRate k G ≤ packedRate k (aligned k (reader k G)) := by
  rw [packed_eq]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  have he : solveRate k G H C E e =
      expectation secrets fun s ↦ fraction k G H C E e (counts k C s) := by
    simpa only [solveRate,and_true,ite_true] using
      (conditional_mean k G H C E e (fun _ ↦ True))
  refine le_trans (Span.mono_E secrets (fun s ↦ (pair_bounds k G H C E e s).2)) ?_
  rw [← he]
  apply Span.mono_E
  intro s
  split
  next h =>
    have hp := (points_iff k G H C E e (counts k C s) s).mpr ⟨rfl,h.2.2⟩
    have hm : marked k (reader k G) C (base k H C E e) s := (Finset.mem_filter.mp hp).2.2
    rw [ite_eq_left hm]
  split <;> norm_num

theorem certified_nn (G : Algorithm k) : 0 ≤ certifiedRate k G := by
  unfold certifiedRate mass
  conv_lhs => rw [← expectation_const ($ᵗ HType) (0:ℝ)]
  apply Span.mono_E
  intro H
  conv_lhs => rw [← expectation_const (seeds k) (0:ℝ)]
  apply Span.mono_E
  intro C
  conv_lhs => rw [← expectation_const Z (0:ℝ)]
  apply Span.mono_E
  intro E
  conv_lhs => rw [← expectation_const err (0:ℝ)]
  apply Span.mono_E
  intro e
  conv_lhs => rw [← expectation_const secrets (0:ℝ)]
  apply Span.mono_E
  intro s
  split <;> norm_num

theorem single_of_double (G : ∀ j, Algorithm j)
    (h : negligible (fun j ↦ ENNReal.ofReal (doubleRate j (G j)))) :
    negligible (fun j ↦ ENNReal.ofReal (certifiedRate j (G j))) := by
  apply SearchFiber.decay_of_square _ (fun j ↦ certified_nn j _)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (double_lower j _))
    (negligible_ofReal_add h h)

theorem circular_iff_double (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ j, Algorithm j),
      (∀ j, FitsAll j (G j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (doubleRate j (G j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_oneWay hn]
  constructor
  · intro ho B G hg
    let F (j : ℕ) := reader j (G j)
    have hf : ∀ j, Fits j (F j) (B.eval j) := fun j ↦ small j _ (hg j)
    refine negligible_of_le ?_ (negligible_ofReal_add (transfer hl B F hf) (ho B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact (double_upper j _).trans (sub_le_iff_le_add.mp (le_abs_self _))
  intro h B F hf
  exact from_completion hl B F hf (single_of_double _
    (h (cost B) (fun j ↦ complete j (F j)) (fun j ↦ complete_gates j _ B (hf j))))

theorem failure_iff_double (hl : Hard size) :
    ¬Circular ↔ ∃ (B : Polynomial ℕ) (G : ∀ j, Algorithm j),
      (∀ j, FitsAll j (G j) (B.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (success j (G j))) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (doubleRate j (G j))) := by
  constructor
  · intro h
    obtain ⟨B,G,hg,hs,hc⟩ := (failure_iff_certified hl).mp h
    exact ⟨B,G,hg,hs,fun hd ↦ hc (single_of_double G hd)⟩
  rintro ⟨B,G,hg,_,hd⟩ h
  exact hd ((circular_iff_double hl).mp h B G hg)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
