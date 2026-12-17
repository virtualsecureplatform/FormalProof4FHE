import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleSpan

/-! # From the projected experiment to individual alternating changes -/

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

variable (A : Anchors (dimension k))

variable (F : Edges k → ℝ) {ε : ℝ}

theorem chain (h : ∀ z w, Single k A w → |F (z+w) - F z| ≤ ε)
    (z : Piv) :
    |F (reduce k A z) - F 0| ≤ (((N).choose 2:ℕ):ℝ) * (ε+ε+ε) := by
  obtain ⟨f,hf,ht⟩ := resolve k A z
  have hb (x : Piv) (u : J) : |F (x+f u) - F x| ≤ ε+ε+ε := by
    obtain ⟨a,b,c,ha,hb,hc,he⟩ := ht u
    rw [he,← add_assoc,← add_assoc]
    apply (abs_sub_le _ (F (x+a+b)) _).trans
    have hv := (abs_sub_le (F (x+a+b)) (F (x+a)) (F x)).trans
      (add_le_add (h _ _ hb) (h _ _ ha))
    linarith [h (x+a+b) c hc]
  have hs (S : Finset J) : |F (∑ u ∈ S, f u) - F 0| ≤ S.card * (ε+ε+ε) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert u S hu ih =>
      rw [Finset.sum_insert hu,add_comm (f u),Finset.card_insert_of_notMem hu,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * _)]
      exact (abs_sub_le _ (F (∑ v ∈ S, f v)) _).trans (add_le_add (hb _ _) ih)
  rw [hf]
  simpa only [Finset.card_univ,Fintype.card_fin,Triangle.Index] using hs Finset.univ

theorem comparison (hk : 7 ≤ k) (D : ViewObserver k)
    (h : ∀ z w, Single k (anchors k hk) w → |test k D (z+w) - test k D z| ≤ ε) :
    |Leakage.gap k Q (readout k D) - score k D| ≤ ((N*N:ℕ):ℝ) * (ε+ε+ε) := by
  rw [← test_zero,score,abs_sub_comm,
    ← Finset.expect_const (s := Finset.univ (α := Piv)) Finset.univ_nonempty (test k D 0),
    ← Finset.expect_sub_distrib]
  apply (Finset.abs_expect_le _ _).trans
  refine Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_
  rw [project,dite_eq_left hk]
  have hn := (abs_nonneg _).trans (h 0 0 (single_zero k _))
  apply (chain k _ _ h z).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (N).choose 2 ≤ N*N by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
