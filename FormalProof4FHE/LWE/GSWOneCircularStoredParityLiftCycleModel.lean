import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftProject

/-! # Exact affine representation modulo the anchored four-cycles -/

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

def model (h : ℕ) : Model k :=
  ⟨-((h.choose 2 : ℕ) : R) • root k A,fun i ↦ ((h : R)-1) • spoke k A i⟩

theorem size_on_layer (hk : 7 ≤ k) (j : Fin (N+1)) (s : Secret k)
    (hs : Holds k (layer k j) s) : (ones k s).card = j.val := by
  have he := (weight_eq k s).symm.trans ((layer_iff k j s).mp hs)
  have hq : N < modulus k :=
    (Overlap.room k hk).trans_le (by
      simp only [modulus,cutoff]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have h₁ : (ones k s).card ≤ N := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (ones k s)
  have ht := congrArg ZMod.val he
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (h₁.trans_lt hq),
    Nat.mod_eq_of_lt (show j.val < modulus k by omega)] at ht
  exact ht

theorem represent (hk : 7 ≤ k) (j : Fin (N+1)) (s : Secret k)
    (hs : Holds k (layer k j) s) :
    sig s - reduce k A (sig s) = eval k (model k A j.val) s := by
  have hd (i : I) : degrees k (sig s) i • spoke k A i =
      -(if s i then ((j.val:R)-1) • spoke k A i else 0) := by
    rw [degrees_eq,(layer_iff k j s).mp hs]
    cases h : s i
    · simp [binaryEmbed,h]
    simp only [binaryEmbed,h,ite_true,mul_one]
    rw [← neg_sub (j.val : R) 1,neg_smul]
  change sig s - (sig s + (∑ i, degrees k (sig s) i • spoke k A i) -
    total k (sig s) • root k A) = _
  simp only [hd,Finset.sum_neg_distrib,total_eq,size_on_layer k hk j s hs,eval,linear,model]
  abel

def project : Piv →+ Piv := if hk : 7 ≤ k then reduce k (anchors k hk) else 0

theorem patch (hk : 7 ≤ k) (j : Fin (N+1)) :
    ∃ w : Batch k, ∀ s, Holds k (layer k j) s → ∀ z : Piv,
      adjusted k (project k (z - sig s)) s = phase k (w + (0,expand k (project k z))) s := by
  refine ⟨translateBy k (model k (anchors k hk) j.val),fun s hs z ↦ ?_⟩
  rw [phase_add,phase_model,adjusted,Pi.add_apply,phase_real,map_sub,
    ← represent k _ hk j s hs]
  simp only [project,dite_eq_left hk,phase,map_sub,vecMul_zero,sub_zero]
  abel

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
