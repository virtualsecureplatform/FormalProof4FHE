module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteKeys
public import FormalProof4FHE.HasteBoots.HayateSwitchStream

@[expose] public section
/-! Uniform 65,536-byte responses at all byte addresses. At a
digest input the verifier uses the leading 64 bytes. At each challenge
address a fixed local continuation may supply the extra rejection words. -/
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

abbrev Suffix := Fin digestSuffix → Byte
abbrev Table (L : ℕ) := HayateWide.Oracle Digest (Other L) Response
abbrev Extra := Digest → Response → Response

def divide : Response ≃+ Digest × Suffix where
  toEquiv := (Equiv.arrowCongr (finSumFinEquiv (m := 64) (n := digestSuffix)).symm
    (Equiv.refl Byte)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  map_add' _ _ := rfl

theorem leading (v : Response) (j : Fin 64) :
    (divide v).1 j = v (Fin.castAdd digestSuffix j) := rfl

def continuation (extra : Extra) (f : Coins) : Coins := fun d => extra d (f d)

def extend (rest : Digest → List HayateTape.Word) : Extra :=
  fun d v => (Stream.extended (fun _ => v) rest).more d

theorem extended (rest : Digest → List HayateTape.Word) (f : Coins) :
    (⟨f,continuation (extend rest) f⟩ : Feed) = Stream.extended f rest := rfl

def reader (L : ℕ) (extra : Extra) : Access (Address L) Response where
  digest k := if hx : ∃ x, enc L x = k then
    .ask (.inr hx.choose) (fun v => .done (divide v).1)
    else .done 0
  challenge d := .ask (.inl d) fun v => .done (v,extra d v)
  hash_cost _ _ := by split <;> simp [Reads.cost]
  draw_cost _ _ := le_rfl

variable {L : ℕ} (extra : Extra) (t : Table L)

def draws (t : Table L) : Coins := fun d => t (.inl d)

def hashes (t : Table L) : HayatePurification.Hash (Other L) := fun k => (divide (t (.inr k))).1

theorem reader_hash : (reader L extra).hash t = ideal (enc L) (hashes t) := by
  funext k
  simp only [Access.hash,reader,ideal,cache]
  split <;> rfl

theorem reader_feed :
    (reader L extra).coins t = ⟨draws t,continuation extra (draws t)⟩ := rfl

theorem digest_at (x : Other L) : (reader L extra).hash t (enc L x) = (divide (t (.inr x))).1 := by
  rw [reader_hash,ideal_key]; rfl

variable (f : Coins) (h : HayatePurification.Hash (Other L)) (u : Other L → Suffix)

theorem combined :
    (reader L extra).api (HayateWide.table divide f h u) = backend (ideal (enc L) h) := by
  have eq : hashes (HayateWide.table divide f h u) = h := by
    funext x
    change (divide (divide.symm (h x,u x))).1 = _
    rw [divide.apply_symm_apply]
  rw [Access.api,reader_hash,eq]

theorem combined_feed :
    (reader L extra).coins (HayateWide.table divide f h u) = ⟨f,continuation extra f⟩ := rfl


end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
