import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileSolutionAdaptive

/-! # Signed solver outputs under changes preserving the entire SIS matrix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)


local notation "read" => unpack g PP




theorem shifted_matrix (s t : Secret k) (v : View k) :
    SignedSIS.matrix k (shifted k e s t v) = SignedSIS.matrix k v := by
  refine congrArg (SignedSIS.augment k) (table_match k _ _ ?_ ?_)
  · simp only [shifted,unpack,readView_storeTranscript,revise]
  intro j
  have hz : residual k e t s (TopBit.row k j) = 0 := by
    simp only [residual,Layout.cross,TopBit.row,Fin.addCases_left]
  simp only [shifted,unpack,readView_storeTranscript,revise,Pi.sub_apply,hz,sub_zero]

structure Window where
  layout : LayoutAt depth k
  center : Secret k
  positions : Fin (k+1) ↪ Fin (depth k)

variable (U : SignedSIS.Solver k) (w : Window k)

def retry (v : View k) := shifted k w.layout (leg k (U v)) w.center v

def changedCount (v : View k) :=
  (Finset.univ.filter fun l : Fin (k+1) ↦
    leg k (U v) (w.layout (.inl (w.positions l))) ≠
    leg k (U (retry k U w v)) (w.layout (.inl (w.positions l)))).card

def unstable (v : View k) : Prop :=
  SignedSIS.matrix k (retry k U w v) = SignedSIS.matrix k v ∧
  ((((k:ℝ)+1 - 2 * changedCount k U w v)^2)^2 < ((k:ℝ)+1)^3)

def retryProbe : Probe k := ⟨w.layout,w.center,
  ⟨fun _ ↦ w.positions,fun v l ↦ leg k (U v) (w.layout (.inl (w.positions l)))⟩⟩

theorem retry_cost {b : ℕ} (hu : SignedSIS.SmallSolver k b U) :
    selectionCost k (retryProbe k U w).selector b := by
  refine ⟨fun l j ↦ (Builds.constant _ (decide (w.positions l = j))).budget (Nat.zero_le _),?_⟩
  intro l
  exact (hu.2 (.inl (.inl (w.layout (.inl (w.positions l)))))).1

variable {m : ℕ} (W : Fin (m+1) → Window k)

theorem regular_unstable (v : View k) (h : SignedSIS.Solves k v (U v))
    (hr : ¬ exceptionalSolution k (retryProbe k U ∘ W) v) (j : Fin (m+1)) :
    unstable k U (W j) v := by
  refine ⟨shifted_matrix k _ _ _ _,lt_of_not_ge ?_⟩
  intro hn
  exact hr ⟨U v,h,j,hn⟩

noncomputable def unstableSuccess :=
  plantedMass k (fun v ↦ SignedSIS.Solves k v (U v) ∧ ∀ j, unstable k U (W j) v)

theorem failure_unstable (hl : Hard depth) (hf : ¬ Circular) :
    ∃ (C : Polynomial ℕ) (F : ∀ j, SignedSIS.Solver j),
      (∀ j, SignedSIS.SmallSolver j (C.eval j) (F j)) ∧
      ∀ (L : Polynomial ℕ) (W : ∀ j, Fin (L.eval j + 1) → Window j),
        ¬ negligible (fun j ↦ ENNReal.ofReal (unstableSuccess j (F j) (W j))) := by
  obtain ⟨C,F,hc,hn⟩ := failure_regular hl hf
  refine ⟨C,F,hc,?_⟩
  intro L W hh
  apply hn L C (fun j ↦ retryProbe j (F j) ∘ W j) (fun j i ↦ retry_cost j _ _ (hc j))
  refine negligible_of_le ?_ hh
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact planted_mono j fun v h ↦ ⟨h.1,regular_unstable j _ _ v h.1 h.2⟩


theorem stable_negligible (hl : Hard depth) (C L : Polynomial ℕ)
    (F : ∀ j, SignedSIS.Solver j) (hc : ∀ j, SignedSIS.SmallSolver j (C.eval j) (F j))
    (W : ∀ j, Fin (L.eval j + 1) → Window j) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (fun v ↦ SignedSIS.Solves j v (F j v) ∧
      ∃ i, ¬ unstable j (F j) (W j i) v))) := by
  refine negligible_of_le ?_ (all_solutions_secure hl L C (fun j ↦ retryProbe j (F j) ∘ W j)
    (fun j i ↦ retry_cost j _ _ (hc j)))
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply planted_mono
  rintro v ⟨h,i,hi⟩
  by_contra hn
  exact hi (regular_unstable j (F j) (W j) v h hn i)

theorem circular_iff_unstable (hl : Hard depth) (L : Polynomial ℕ)
    (W : ∀ j, Fin (L.eval j + 1) → Window j) :
    Circular ↔ ∀ (C : Polynomial ℕ) (F : ∀ j, SignedSIS.Solver j),
      (∀ j, SignedSIS.SmallSolver j (C.eval j) (F j)) →
      negligible (fun j ↦ ENNReal.ofReal (unstableSuccess j (F j) (W j))) := by
  constructor
  · intro h C F hc
    have hh := (SignedSIS.circular_iff
      (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)).mp h
    refine negligible_of_le ?_ (hh C F hc)
    intro j
    apply ENNReal.ofReal_le_ofReal
    exact planted_mono j (B := fun v ↦ SignedSIS.Solves j v (F j v)) (fun _ h ↦ h.1)
  intro h
  by_contra hf
  obtain ⟨C,F,hc,hn⟩ := failure_unstable hl hf
  exact hn L W (h C F hc)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
