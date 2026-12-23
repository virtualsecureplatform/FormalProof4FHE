import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleInterval

/-! # Absorbing the Boolean quadratic correction by bounded translations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


def atom (u : J) : Piv := sig (Orbit.two u)

theorem sparse (s : Secret k) : ∃ S : Finset J, sig s = ∑ i ∈ S, atom k i := by
  refine ⟨Finset.univ.filter (fun u ↦ sig s u = -1),?_⟩
  funext u
  rw [Finset.sum_apply,Finset.sum_filter,Finset.sum_eq_single u]
  · simp only [atom,Orbit.unit_signal,ite_true]
    obtain ⟨i,j,h,rfl⟩ := Triangle.covers u
    cases hi : s i <;> cases hj : s j <;> simp [Triangle.signal_rank,binaryEmbed,hi,hj]
  · intro v _ hv
    simp [atom,Orbit.unit_signal,Ne.symm hv]
  simp

variable (D : ViewObserver k)

noncomputable def pointScore (s : Secret k) (z : Piv) :=
  centered k (adjusted k (project k z)) (readout k D) s

theorem point_bound (s : Secret k) (z : Piv) : |pointScore k D s z| ≤ 2 := by
  have hr (x : Batch k) : |readout k D x| ≤ 1 := by
    rw [readout,Sketch.accept,abs_of_nonneg ENNReal.toReal_nonneg,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  rw [pointScore,centered]
  apply (abs_sub _ _).trans
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (bounded _ _ fun _ ↦ bounded _ _ fun _ ↦ hr _) (bounded _ _ hr)

variable (p : ProbComp (Edges k)) (L : ℕ)

theorem absorb (s : Secret k)
    (h : ∀ i : J, ∀ G : Piv → ℝ, (∀ x, |G x| ≤ 2) →
      |expectation p (fun z ↦ G (z + atom k i)) - expectation p G| ≤ 4 / (L:ℝ)) :
    |expectation p (pointScore k D s) -
      expectation p (fun z ↦ pointScore k D s (z - sig s))| ≤
      ((N*N:ℕ):ℝ) * (4 / (L:ℝ)) := by
  obtain ⟨S,hS⟩ := sparse k s
  let F := fun x ↦ expectation p (fun z ↦ pointScore k D s (z+x))
  have he (i : J) (_ : i ∈ S) (x : Piv) : |F (x+atom k i) - F x| ≤ 4 / (L:ℝ) := by
    simpa only [F,add_right_comm _ (atom k i),add_assoc,add_comm (atom k i)] using
      h i (fun z ↦ pointScore k D s (z+x)) (fun _ ↦ point_bound k D s _)
  have ht := telescope _ F S (-(sig s)) he
  rw [← hS,neg_add_cancel] at ht
  have hn : S.card ≤ N*N := (Finset.card_le_univ _).trans (by
    simp only [Triangle.Index,Fintype.card_fin,Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  simp only [F,add_zero,← sub_eq_add_neg] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
