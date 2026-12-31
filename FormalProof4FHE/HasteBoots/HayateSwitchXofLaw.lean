module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackLaw

@[expose] public section
/-! Restrict the byte-indexed ideal world to the 65,536-byte
prefix at every allowed input. All bytes after that boundary can be fixed
independently. Repeated inputs consult the same coordinates. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateProbeFinding (Rule)
open HayateDatabase (cache)
open HayateAverage (mean)
open Quantum OracleSpec

variable {X V B : Type} {a : Setup} {q : ℕ}
open HayateClean (Work)
open HayateWide (Reads)
open HayateWire (contents)

namespace Single

namespace Xof
open InputIndexedOracle (World Coordinate law shake)
open HayateSplice (splice)
open MeasureTheory
open HayateWave (mass cut)
open HayateTape (Word)
variable {L k : ℕ}


def input (L : ℕ) : Address L ↪ Bytes :=
  (index L).toEmbedding.trans ⟨contents,HayateFramed.uniqueBytes⟩

theorem inl (d : Digest) : input L (.inl d) = Registry.shakeInput d := left d
theorem inr (x : Other L) : input L (.inr x) = enc L x := rfl

def coord (u : Address L × Fin (responseWords*8)) : Coordinate := .inl (input L u.1,u.2.val)

theorem distinct : Function.Injective (coord (L := L)) := by
  intro u v eq
  have h := Prod.mk.inj (Sum.inl.inj eq)
  exact Prod.ext ((input L).injective h.1) (Fin.ext h.2)

def core : Coordinate → Bool
  | .inl (_,j) => decide (j < responseWords*8)
  | .inr _ => false

def table (L : ℕ) (w : World) : Table L := fun x j => shake w (input L x) j.val

theorem measurable_table (L : ℕ) : Measurable (table L) := by
  unfold table shake
  fun_prop

theorem table_eq (w y : World) : table L (splice core (w,y)) = table L y := by
  funext x j
  simp only [table,shake,splice,core,decide_eq_true_eq,ite_eq_left j.isLt]

theorem outside (w y : World) (x : Bytes) (j : ℕ) (le : responseWords*8 ≤ j) :
    shake (splice core (w,y)) x j = shake w x j := by
  simp only [shake,splice,core,decide_eq_true_eq,ite_eq_right (not_lt.mpr le)]

theorem uniform (v : Table L → ℝ) : (∫ w, v (table L w) ∂law) = mean v := by
  let read : World → Address L × Fin (responseWords*8) → Byte := fun w i => w (coord i)
  let e : (Address L × Fin (responseWords*8) → Byte) ≃ Table L := Equiv.curry _ _ _
  have h : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
  have hv := (measurable_of_countable (v ∘ e)).stronglyMeasurable
  change (∫ w, (v ∘ e) (read w) ∂law) = _
  rw [← integral_map_of_stronglyMeasurable h hv]
  have eq : law.map read = ProbabilityTheory.uniformOn Set.univ :=
    InputIndexedOracle.finite_coordinates_uniform _ distinct
  rw [eq,HayateLaw.average]
  exact (HayateRandomTape.reindex e.symm v).symm

variable {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (rest : World → S) (ms : Measurable rest) (f : S → Table L → ℝ)

include ms in
theorem integrable : Integrable (fun w => f (rest w) (table L w)) law := by
  let h := fun w => (rest w,table L w)
  have mh : Measurable h := ms.prodMk (measurable_table L)
  have int : Integrable (Function.uncurry f) (law.map h) := Integrable.of_finite
  exact int.comp_measurable mh

include ms in
theorem disintegrate (fixed : ∀ w y, rest (splice core (w,y)) = rest w) :
    (∫ w, f (rest w) (table L w) ∂law) = ∫ w, mean (f (rest w)) ∂law := by
  rw [HayateSplice.split core (integrable rest ms f)]
  simp only [fixed,table_eq,uniform]

end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
