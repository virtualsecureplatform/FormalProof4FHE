import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountSideSIS
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstDualHardness

/-! # Polynomial lists of SIS witnesses on successful recoveries -/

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

variable (B : Batch k)


open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows (index)
open Correction.Affine.Rigidity.Public.Rows.Projection (HSeed Columns Lift.Image Lift.project pack)
local notation "J" => Option (Fin N) × Fin M
local notation "U" => ZMod W
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash
local notation "Yspace" => Lift.Image k



open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic



variable {m : ℕ} (T : Fin (m+1) → SideSolver k)

def hit (H : HSeed k) (a : Secret k) (X : Batch k) (i : Fin (m+1)) :=
  solved k a (T i) (matrix k H (save X)) (visible k X)

noncomputable def uncoveredWins :=
  expectation ($ᵗ Secret k) fun a ↦ expectation ($ᵗ HSeed k) fun H ↦
    expectation (key a) fun X ↦
      if f (save X) = a ∧ ∀ i, ¬hit k T H a X i then (1:ℝ) else 0

theorem miss_le : uncoveredWins k f T ≤ wins k f := by
  simp only [uncoveredWins,wins_joint,Fragile.freshJoint,Span.bind_E,expectation_pure]
  apply Span.mono_E
  intro a
  conv_rhs => rw [← expectation_const ($ᵗ HSeed k)
    (expectation (key a) fun X ↦ if f (save X) = a then (1:ℝ) else 0)]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro X
  split_ifs <;> first | norm_num1; done | grind

private theorem indicator_cover (p : Prop) (q : Fin (m+1) → Prop)
    [Decidable p] [DecidablePred q] [Decidable (p ∧ ∀ i, ¬q i)] :
    (if p then (1:ℝ) else 0) ≤ (if p ∧ ∀ i, ¬q i then (1:ℝ) else 0) +
      ∑ i, if q i then (1:ℝ) else 0 := by
  have hn (i) : 0 ≤ if q i then (1:ℝ) else 0 := by split <;> norm_num
  by_cases h : ∃ i, q i
  · obtain ⟨i,hi⟩ := h
    have he := Finset.single_le_sum (s := Finset.univ) (fun i _ ↦ hn i) (Finset.mem_univ i)
    rw [ite_eq_left hi] at he
    split_ifs <;> linarith
  push Not at h
  simp [h]

theorem list_bound :
    wins k f ≤ uncoveredWins k f T + ∑ i, assisted k (T i) := by
  simp only [uncoveredWins,wins_joint,Fragile.freshJoint,Span.bind_E,expectation_pure,assisted,linked]
  rw [← Span.sum_E,← expectation_add]
  apply Span.mono_E
  intro a
  rw [← Span.sum_E,← expectation_add]
  conv_lhs => rw [← expectation_const ($ᵗ HSeed k)
    (expectation (key a) fun X ↦ if f (save X) = a then (1:ℝ) else 0)]
  apply Span.mono_E
  intro H
  rw [← Span.sum_E,← expectation_add]
  apply Span.mono_E
  intro X
  exact indicator_cover (f (save X) = a) (hit k T H a X)

theorem some_hit :
    ∃ i, wins k f ≤ uncoveredWins k f T + ((m+1:ℕ):ℝ) * assisted k (T i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ assisted k (T i)) Finset.univ_nonempty
  refine ⟨i,(list_bound k f T).trans (add_le_add le_rfl ?_)⟩
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum hi


def Uncovered (F : ∀ j, Guess j) : Prop :=
  ∀ (A Q : Polynomial ℕ) (G : ∀ j, Fin (Q.eval j + 1) → SideSolver j),
    (∀ j i, SideFits j (G j i) (A.eval j)) →
    ¬negligible (fun j ↦ ENNReal.ofReal (uncoveredWins j (F j) (G j)))

theorem uncovered_iff (hs : UniformSIS) (F : ∀ j, Guess j) :
    Uncovered F ↔ ¬negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  constructor
  · intro h hn
    let G : ∀ j, Fin ((0 : Polynomial ℕ).eval j + 1) → SideSolver j :=
      fun _ _ _ _ _ _ ↦ 0
    apply h 0 0 G
    · intro j i a v r
      rw [Polynomial.eval_zero]
      exact Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant 0
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (miss_le j (F j) (G j))) hn
  intro h A Q G hg hn
  choose i hi using fun j ↦ some_hit j (F j) (G j)
  have hb := assisted_secure hs A (fun j ↦ G j (i j)) (fun j ↦ hg j (i j))
  apply h
  refine negligible_of_le ?_ (negligible_ofReal_add hn (scaled (Q+1) hb))
  intro j
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact ENNReal.ofReal_le_ofReal (hi j)

theorem failure_iff_uncovered (hl : Hard dimension) (hs : UniformSIS) :
    ¬Circular ↔ ∃ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, TopFits j (F j) (B.eval j)) ∧ Uncovered F := by
  simp_rw [uncovered_iff hs]
  rw [circular_iff_high hl,HighHard]
  push Not
  rfl

theorem failure_iff_uncovered_binary (hl : Hard depth) :
    ¬Circular ↔ ∃ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, TopFits j (F j) (B.eval j)) ∧ Uncovered F :=
  failure_iff_uncovered (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    depth_le hl) (uniformSIS_of_binary hl)


theorem uniform_failure_of_cover (hl : Hard dimension)
    (hc : ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, TopFits j (F j) (B.eval j)) →
      ∃ (A Q : Polynomial ℕ) (G : ∀ j, Fin (Q.eval j + 1) → SideSolver j),
        (∀ j i, SideFits j (G j i) (A.eval j)) ∧
        negligible (fun j ↦ ENNReal.ofReal (uncoveredWins j (F j) (G j))))
    (hn : ¬Circular) : ¬UniformSIS := by
  intro hs
  obtain ⟨B,F,hf,hu⟩ := (failure_iff_uncovered hl hs).mp hn
  obtain ⟨A,Q,G,hg,he⟩ := hc B F hf
  exact hu A Q G hg he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
