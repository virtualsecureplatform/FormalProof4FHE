import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeGates

/-! # Full-key selection among polynomially many observations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret Body)
open scoped Classical


open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash


open Correction.Affine.Rigidity.Public.Rows (rows index Coords witness Mask)





variable (k : ℕ)
local notation "W" => width k
local notation "M" => count k
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)


local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "Hdraw" => ($ᵗ HSeed k)
variable (P : Lift.Probe k) (A : Reader k)

def proposes (H : HSeed k) (v : View k) :=
  A (matrix k H v) (raw k v).1 (P H (raw k v).2)

def hits (H : HSeed k) (v : View k) :=
  Solves k (matrix k H v) (proposes k P A H v)

noncomputable def hitValue (H : HSeed k) (v : View k) :=
  if hits k P A H v then (1:ℝ) else 0

theorem observed_eq :
    Lift.success k P (asAlgorithm k A) =
      expectation Hdraw (fun H ↦ expectation K (hitValue k P A H)) := by
  unfold Lift.success Lift.original
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext H
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext v
  unfold hitValue hits proposes
  by_cases h : Solves k (matrix k H v) (A (matrix k H v) (raw k v).1 (P H (raw k v).2)) <;>
    simp [h,Lift.verify,asAlgorithm,probOutput_pure]

variable {m : ℕ} (L : Fin m → Lift.Probe k) (G : Fin m → Reader k)

noncomputable def anyHit :=
  expectation Hdraw fun H ↦ expectation K fun v ↦
    if ∃ i, hits k (L i) (G i) H v then (1:ℝ) else 0

theorem any_bound :
    anyHit k L G ≤ ∑ i, Lift.success k (L i) (asAlgorithm k (G i)) := by
  simp_rw [observed_eq]
  rw [← Span.sum_E]
  apply Span.mono_E
  intro H
  rw [← Span.sum_E]
  apply Span.mono_E
  intro v
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ hitValue k (L i) (G i) H v := by
    unfold hitValue
    split <;> norm_num
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    exact le_trans (by simp [hitValue,hi] : (1:ℝ) ≤ hitValue k (L i) (G i) H v)
      (Finset.single_le_sum hn (Finset.mem_univ i))
  exact Finset.sum_nonneg hn

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem list_secure (hl : Hard depth) (B Q : Polynomial ℕ)
    (P : ∀ j, Fin (Q.eval j + 1) → Lift.Probe j)
    (A : ∀ j, Fin (Q.eval j + 1) → Reader j)
    (ha : ∀ j i, JointFits j (consult j (P j i) (A j i)) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (anyHit j (P j) (A j))) := by
  let g := fun j i ↦ Lift.success j (P j i) (asAlgorithm j (A j i))
  choose i _ hi using fun j ↦ Finset.exists_max_image Finset.univ (g j) Finset.univ_nonempty
  have hh := observed_secure hl B (fun j ↦ P j (i j)) (fun j ↦ A j (i j)) (fun j ↦ ha j (i j))
  refine negligible_of_le ?_ (scaled (Q+1) hh)
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (any_bound j _ _).trans ((Finset.sum_le_sum (hi j)).trans ?_)
  simp [g]

/-- Accepted full-view outputs that none of the observers reproduce. -/
noncomputable def outsideList (f : Guess k) :=
  expectation Hdraw fun H ↦ expectation K fun v ↦
    let u := candidate k v (f v)
    if Solves k (matrix k H v) u ∧
      ∀ i, proposes k (L i) (G i) H v ≠ u then (1:ℝ) else 0

theorem outside_bound (f : Guess k) :
    outsideList k L G f ≤ jointSuccess k f ∧
      jointSuccess k f ≤ outsideList k L G f + anyHit k L G := by
  unfold outsideList jointSuccess anyHit
  rw [← expectation_add]
  constructor
  · apply Span.mono_E
    intro H
    apply Span.mono_E
    intro v
    dsimp only
    split_ifs <;> grind
  apply Span.mono_E
  intro H
  rw [← expectation_add]
  apply Span.mono_E
  intro v
  dsimp only
  unfold hits
  split_ifs <;> grind

theorem circular_iff_outside (hl : Hard depth) (B Q : Polynomial ℕ)
    (P : ∀ j, Fin (Q.eval j + 1) → Lift.Probe j)
    (A : ∀ j, Fin (Q.eval j + 1) → Reader j)
    (ha : ∀ j i, JointFits j (consult j (P j i) (A j i)) (B.eval j)) :
    Circular ↔ ∀ (U : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (U.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (outsideList j (P j) (A j) (F j))) := by
  rw [circular_iff_joint
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro h U F hf
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (outside_bound j _ _ _).1)
      (h U F hf)
  intro h U F hf
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (outside_bound j _ _ _).2)
    (negligible_ofReal_add (h U F hf) (list_secure hl B Q P A ha))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
