import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotCompletion

/-! # Partial guesses against both uniform matrices -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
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

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "TSet" => Finset (Fin N)
local notation "Depth" => Fin (depth k)

variable (T : Finset (Fin (dimension k))) (ht : T.card + depth k ≤ size k)

theorem best_partial (j : Fin N) (a : ℕ) :
    ∃ g, SmallFinder k g a ∧ ∀ u, SmallFinder k u a →
      completionRate k T j u ≤ completionRate k T j g := by
  let S := Finset.univ.filter fun g ↦ SmallFinder k g a
  have hn : S.Nonempty := ⟨fun _ ↦ blank k,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fixed_small k _ _⟩⟩
  obtain ⟨g,hg,hm⟩ := Finset.exists_max_image S (completionRate k T j) hn
  exact ⟨g,(Finset.mem_filter.mp hg).2,fun u hu ↦ hm u
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)⟩

noncomputable def partialPeak (j : Fin N) (a : ℕ) :=
  completionRate k T j (best_partial k T j a).choose

theorem partial_peak_small (hd : Hard depth) (P : Polynomial ℕ)
    (U : ∀ j, Finset (Fin (dimension j))) (l : ∀ j, Fin (dimension j))
    (hu : ∀ j, (U j).card + depth j ≤ size j) (hl : ∀ j, l j ∉ U j) :
    negligible (fun j ↦ ENNReal.ofReal (partialPeak j (U j) (l j) (P.eval j))) :=
  partial_secure (uniformSIS_of_binary hd) P U l hu hl _
    (fun j ↦ (best_partial j (U j) (l j) (P.eval j)).choose_spec.1)

def nearHit (j : Fin N) (C B : CType) (t : Secret k) : Prop :=
  ∃ u, jointKernel k j C B u ∧ agreesOff k T t u

noncomputable def nearScore (j : Fin N) (C B : CType) (t : Secret k) : ℝ :=
  if ¬ ambiguous k T C ∧ nearHit k T j C B t then 1 else 0

theorem near_point (j : Fin N) (C : CType) (t : Secret k) :
    Q * (expectation matrices fun B ↦ nearScore k T j C B t) ≤
      if completable k T j C t then (1:ℝ) else 0 := by
  split
  next h =>
    obtain ⟨u,hj,hu,ha⟩ := h
    have hn : blank k ≠ u := by
      intro he
      subst u
      contradiction
    refine le_trans ?_ (hit_exact k 0 u hn).le
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ Q)
    apply Span.mono_E
    intro B
    unfold nearScore
    split
    next hx =>
      obtain ⟨hc,w,hw,he⟩ := hx
      have hh : u = w := completion_unique k T C hc u w
        (fun i hi ↦ (ha i hi).symm.trans (he i hi)) (hu.trans hw.2.1.symm)
      simp [hit,hh,hw.2.2]
    exact hit_nonneg k 0 u B
  next h =>
    have he (B) : nearScore k T j C B t = 0 := by
      unfold nearScore
      split
      next hx =>
        obtain ⟨_,w,hw,he⟩ := hx
        exact (h ⟨w,hw.1,hw.2.1,he⟩).elim
      rfl
    simp only [he,expectation_const,mul_zero,le_refl]

theorem near_rate (j : Fin N) (g : Finder k) (a : ℕ) (hg : SmallFinder k g a) :
    Q * (expectation matrices fun C ↦ expectation matrices fun B ↦ nearScore k T j C B (g C))
      ≤ partialPeak k T j a := by
  refine le_trans ?_ ((best_partial k T j a).choose_spec.2 g hg)
  rw [← expectation_const_mul,completionRate,Fintype.expect_eq_sum_div_card,
    ← SquaredBias.expectation_uniform_eq_sum_div]
  exact Span.mono_E _ fun C ↦ near_point k T j C (g C)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
