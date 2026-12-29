module
public import FormalProof4FHE.HasteBoots.HayateVcErrors
public import VCVio.Quantum.VC.Merkle.MultiExtractable

@[expose] public section
/-!
# Finite-query multi-extractability under shared hashing

The P1–P5 games here use one quantum random function. Its domain
encodes the inputs to the parser, including any address fields.
The nonadaptive proof is an expanded path log. This assertion concerns
the commitment games. It does not replace an interactive protocol by
a compiled noninteractive one.
-/
namespace FormalProof4FHE.HasteBoots.HayateVcSecurity

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open HayatePathCheck (Format Proof)
open HayateConditions (scheme checker len cells extraction probe report conditions q1_le q2_le)
open HayateVcErrors (errors amplitudes offline)
open Quantum OracleSpec Convexity Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
universe v w

variable {X M S C Z : Type} {l k : ℕ} [Fintype X] [DecidableEq X]

abbrev good (X : Type) : Set (Database X Digest) := {D | D.CollisionFree}

section
variable [UniformAnswerMeasure (X →ₒ Digest)]

theorem instability (t : ℕ) :
    Database.instability (offlineLabel (good X)) t ≤ (t : ℝ≥0∞)/2^512 := by
  rw [Database.instability_eq_iSup,HayateDatabase.Probe.cardinality,Nat.cast_pow,Nat.cast_ofNat]
  refine iSup_le fun b => iSup_le fun D => iSup_le fun e => iSup_le fun small =>
    iSup_le fun x => iSup_le fun empty => ?_
  subst b
  apply ENNReal.div_le_div_right
  refine Nat.cast_le.mpr ((card_le_card (t := D.values) ?_).trans
    (D.card_values_le.trans small.le))
  intro y hy
  by_contra new
  apply (mem_filter.mp hy).2
  apply Bool.eq_iff_iff.mpr
  simp only [offlineLabel_eq_true_iff,good,Set.mem_ofPred_eq,
    Database.collisionFree_update_some_iff empty new]

theorem bad (t : ℕ) (w : ℝ≥0∞) :
    offlineBadError (good X) t w ≤ 24 * (t : ℝ≥0∞) * t * (t/2^512) :=
  (min_le_right _ _).trans
    (mul_le_mul' (mul_le_mul' le_rfl (min_le_right _ _)) (instability _))

variable (a : Format X M S C l) (commit : Format.Commit X M C l k)

theorem offline_le (t : ℕ) (w : ℝ≥0∞) (qs : ℕ) :
    offlineError (ℓ := len l) (Td := cells X l k) (Pf := cells X l k)
      (VC := scheme a commit) (checker a commit) (good X) t w qs ≤ offline k t qs := by
  unfold offlineError
  rw [HayateDatabase.Probe.cardinality,Nat.cast_pow,Nat.cast_ofNat]
  refine (min_le_right _ _).trans ((amplitudes _ _ ?_ (by finiteness)).trans ?_)
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  unfold offline
  exact mul_le_mul' le_rfl (add_le_add (bad _ _) (mul_le_mul' le_rfl
    (ENNReal.div_le_div_right (Nat.cast_le.mpr (q1_le a commit qs)) _)))

end

variable [Fintype M] [DecidableEq M] [Fintype C] [DecidableEq C]
    [Fintype Z] [DecidableEq Z] [AddGroup Z] (enc : X ↪ Input)
    (a : Format X M S C l) (commit : Format.Commit X M C l k)
    (code : TpDCode 1 (DmOf (len l) M (cells X l k)) Z)

theorem security :
    IsMultiExtractableWith.{v,w} (ℓ := len l) (Td := cells X l k) (Pf := cells X l k)
      (scheme a commit) (compressedVCOracle 1 X Digest) (extraction enc a k) code
      (fun _ _ => none) (StdSimplex.barycenter : StdSimplex ℝ (Fin 1 → X → Digest))
      (fun H => (romVCOracle 1 X Digest H).mixedRuntime) (errors l k) := by
  let : UniformAnswerMeasure (X →ₒ Digest) := UniformAnswerMeasure.ofFiniteNonempty _
  have h := conditions enc a commit
  refine { admissible := h.admissible
           sim := simulates_compressedVCOracle
           commute := oraclesCommute_compressedVCOracle
           com := HayateRecording.commute enc (probe enc a k) report code
           extract := ?_
           offline := ?_
           online := ?_ }
  · have hc := extractionCorrect_compressedVCOracle_two_mul (checker a commit)
      (extraction enc a k) code h
    apply hc.mono
    intro t wc wm u
    simp only [errors,HayateDatabase.Probe.cardinality,Nat.cast_pow,Nat.cast_ofNat]
    exact ENNReal.div_le_div_right (mul_le_mul' le_rfl (Nat.cast_le.mpr (q2_le a commit))) _
  · have ho := offlineExtractable_compressedVCOracle (checker a commit)
      (extraction enc a k) (fun _ _ => none) (good X) h code
    exact ho.mono (fun t w _ qs => offline_le a commit t w qs)
  exact (HayateRecording.record enc (probe enc a k) report code).mono
    (fun t w _ _ => HayateVcErrors.on_le _ t w)

end
end FormalProof4FHE.HasteBoots.HayateVcSecurity
