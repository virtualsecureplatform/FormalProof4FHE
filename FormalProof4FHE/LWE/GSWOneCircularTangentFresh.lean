import FormalProof4FHE.LWE.GSWOneCircularTangentBody

/-! # A fresh row law for each individual mismatch set -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Fresh
open Recycle Restriction GSWSelfKey GSWSampling Prediction Reduction Interaction Extrapolate

variable {q n d l : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (a : ℕ) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (R rounds : ℕ)
local notation "N" => d.choose 2
local notation "M" => errorCount g n p
local notation "C" => Core.compiler e a g p
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def shifted (S : Groups d) (s : Bits d) : ProbComp (BatchTranscript (ZMod q) d M) :=
  Twin.clean χ a s >>= fun X ↦ generate C R rounds (X.1, X.2 + outer a (offset s S))

theorem distance (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : E ≤ T)
    (S : Groups d) (s : Bits d) :
    tvDist (shifted e a g p χ R rounds S s) (draw (target e a g p S) R rounds s 0) ≤
      loss M R rounds (N*(E+2^a+2^a) + 2^a) + Recycle.cost N M (Fintype.card (Vec q d)) := by
  have hl : evalDist (shifted e a g p χ R rounds S s) =
      evalDist (do
        let f ← ProbComp.sampleIID N χ
        let A ← $ᵗ Table (Vec q d) N
        generate C R rounds (encode (binaryEmbed s) A
          (f + Triangle.signal a s + outer a (offset s S)))) := by
    simp only [shifted, Twin.clean, Twin.fixed, bind_assoc, pure_bind]
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun f ↦ ?_
    conv_lhs => rw [← evalDist_bind_bijective_uniform_cross rows rows.bijective]
    simp only [encode, batch, add_assoc]
  unfold tvDist
  rw [hl]
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID N χ) (by simp)]
  apply tvDist_bind_left_le_const
  intro f hf
  have hsmall (i : Triangle.Index d) := hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
    _ _ f hf i)
  refine real_le C (target e a g p S) R rounds s _ _ _ ?_
    (fun A ↦ shifted_good e a g p s S f A T hb hs (fun i ↦ (hsmall i).trans he))
  intro i
  exact (TFHE.NoiseBounds.centeredRepr_add_natAbs_le _ _).trans
    (Nat.add_le_add (Triangle.small a s f E hsmall i) (outer_small a s S i))

variable (D : Observer g n p)

noncomputable def curve (S : Groups d) :=
  (𝔼 s, score (draw (target e a g p S) R rounds s 0) (Restriction.reduce e g p D)) -
    score ($ᵗ Raw) (Core.test e a g p R rounds D)

theorem comparison (T E : ℕ) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (he : E ≤ T)
    (S : Groups d) :
    |Clique.response χ a (Core.test e a g p R rounds D) S - curve e a g p R rounds D S| ≤
      loss M R rounds (N*(E+2^a+2^a) + 2^a) + Recycle.cost N M (Fintype.card (Vec q d)) := by
  unfold Clique.response Twin.bias curve
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
    sub_sub_sub_cancel_right, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  have h := (tvDist_bind_right_le (Restriction.reduce e g p D) _ _).trans
    (distance e a g p χ R rounds T E hb hs hχ he S s)
  rw [shifted, bind_assoc] at h
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans h

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Fresh
