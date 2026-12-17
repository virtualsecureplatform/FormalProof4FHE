import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixBallRate

/-! # Genuine approximate recoveries that persist under tangent corrections -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (s : Secret k) (C : Seed k) (m : ℕ)
variable (G : Secret k → Response k)

open IntervalCover.Circuit.Gates.Validation (interval select)
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
open Fragile (distance)
local notation "w" => width k
variable (d : ℕ)

variable (J : Secret k → Finset (Secret k))
variable (Q : Polynomial ℕ)

theorem close_secure (hl : Hard size) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (r : ℕ → ℕ) (Y : ∀ j, Secret j → Finset (Secret j))
    (hy : ∀ᶠ j in Filter.atTop, ∀ t, quota j * ballSize j (r j) ≤ (Y j t).card) :
    negligible (fun j ↦ ENNReal.ofReal (closeRate j (F j) (r j) (Y j))) := by
  have hh := list_secure hl (queryPoly (ballPoly B)) (fun j ↦ ballFamily j (F j) (r j))
    (fun j t ↦ tangent_fits j _ _ (ball_gates j (F j) t (r j) B (hf j)))
    (fun j ↦ ballSize j (r j)) Y (by
      filter_upwards [hy,distance_room] with j hj he
      exact ⟨ball_pos j _,hj,ball_lists j _ _ he⟩)
  refine negligible_of_eventuallyLE ?_ hh
  filter_upwards [distance_room] with j hj
  rw [close_eq _ _ _ _ hj]

theorem triangle_distance (x y z : Secret k) :
    distance k x z ≤ distance k x y + distance k y z := by
  unfold distance
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and] at hi ⊢
  exact or_iff_not_imp_left.mpr (fun he h ↦ hi ((not_not.mp he).trans h))

def retainedCount (A : Table k) (e : Body k) :=
  ((J s).filter fun u ↦ distance k (f (skewView k s A e u)) (onActual k f s A e) ≤ d).card

variable (a : ℕ)

def persists (A : Table k) (e : Body k) :=
  distance k (onActual k f s A e) s ≤ a ∧
    (J s).card ≤ Q.eval k * retainedCount k f s d J A e

noncomputable def persistsRate :=
  expectation secrets fun t ↦ expectation ($ᵗ AType) fun A ↦ expectation err fun e ↦
    if persists k f t d J Q a A e then (1:ℝ) else 0

theorem persists_bound (hy : ∀ t, 0 < (J t).card) :
    persistsRate k f d J Q a ≤ ((Q.eval k : ℕ) : ℝ) * closeRate k f (d+a) J := by
  rw [persistsRate,closeRate,← expectation_const_mul]
  apply Span.mono_E
  intro t
  rw [← expectation_const_mul]
  apply Span.mono_E
  intro A
  rw [← expectation_const_mul]
  apply Span.mono_E
  intro e
  split
  next h =>
    have hc : retainedCount k f t d J A e ≤ closeCount k f t (d+a) J A e := by
      apply Finset.card_le_card
      intro u hu
      obtain ⟨hu,hd⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hu,(triangle_distance k _ _ _).trans (Nat.add_le_add hd h.1)⟩
    rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hy t : 0 < ((J t).card:ℝ)),one_mul]
    exact_mod_cast h.2.trans (Nat.mul_le_mul_left _ hc)
  positivity

theorem persists_secure (hl : Hard size) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (r h : ℕ → ℕ) (Y : ∀ j, Secret j → Finset (Secret j))
    (hy : ∀ᶠ j in Filter.atTop, ∀ t, quota j * ballSize j (r j + h j) ≤ (Y j t).card) :
    negligible (fun j ↦ ENNReal.ofReal (persistsRate j (F j) (r j) (Y j) Q (h j))) := by
  refine negligible_of_eventuallyLE ?_ (scaled Q (close_secure hl B F hf (fun j ↦ r j + h j) Y hy))
  filter_upwards [hy] with j hj
  exact ENNReal.ofReal_le_ofReal (persists_bound j _ _ _ _ _
    (fun t ↦ lt_of_lt_of_le (Nat.mul_pos (quota_pos j) (ball_pos j _)) (hj t)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
