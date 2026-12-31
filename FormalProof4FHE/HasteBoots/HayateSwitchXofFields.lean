module
public import FormalProof4FHE.HasteBoots.HayateSwitchXofLaw

@[expose] public section
/-! Each field draw is a sequential scan from byte zero at the
current transcript digest. The stream may reject any number of complete
little-endian words. No successful draw is lost to a fixed retry limit. -/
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

open Registry (shakeInput)
open HayateGoldSix

def word (w : World) (d : Digest) (j : ℕ) : Word :=
  fun b => shake w (shakeInput d) (8*j+b.val)

def tail (w : World) (d : Digest) : Packed.Tail := fun j => word w d (responseWords+j)

def extra (w : World) : Extra := Packed.extra (tail w)

theorem measurable_extra : Measurable extra := by
  have h : Measurable tail := by
    unfold tail word shake
    fun_prop
  exact Packed.measurable_extra.comp h

theorem extra_eq (w y : World) : extra (splice core (w,y)) = extra w := by
  apply congrArg Packed.extra
  funext d j b
  exact outside _ _ _ _ (by omega)

def scanned (w : World) (d : Digest) (n : ℕ) :=
  (List.range n).map (word w d)

theorem by_index {U : Type} (g : Fin n → U) (h : ℕ → U)
    (eq : ∀ j, g j = h j.val) :
    List.ofFn g = (List.range n).map h := by
  refine List.ext_getElem (by rw [List.length_ofFn,List.length_map,List.length_range]) ?_
  intro j h₁ h₂
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_range,eq]

theorem leading (L : ℕ) (w : World) (d : Digest) :
    List.ofFn (α := Word) (NativeAtomicIndexLaw.blocks responseWords (draws (table L w) d)) =
      scanned w d responseWords := by
  let g : Fin responseWords → Word := NativeAtomicIndexLaw.blocks responseWords (draws (table L w) d)
  refine by_index g (word w d) ?_
  intro j
  change NativeAtomicIndexLaw.blocks responseWords (draws (table L w) d) j =
    (word w d j.val : Fin 8 → Byte)
  funext i
  rw [NativeAtomicIndexLaw.blocks_apply]
  simp only [draws,table,inl,word]

theorem full (L : ℕ) (w : World) (d : Digest) (n : ℕ) :
    Packed.words (draws (table L w) d) (tail w d) n = scanned w d (responseWords+n) := by
  rw [Packed.words,leading,scanned,scanned,List.range_add,List.map_append,List.map_map]
  rfl

def coins (L : ℕ) (w : World) := (reader L (extra w)).coins (table L w)

theorem fields {U : Type} [Fintype U] [Nonempty U] (L : ℕ) (w : World) (d : Digest)
    (room : 32 * (n*6) + 320 ≤ 31 * responseWords) (e : (Fin n → K) ≃ U) (u : U) :
    (coins L w).get (fieldSampler room e).read d = some u ↔
      ∃ (r : Fin (n*6) → NativeFields.Goldilocks) (j : ℕ),
        List.ofFn r <+: Stream.keep (scanned w d j) ∧
        e (CanonicalExtensionSampler.assemble basis r) = u := by
  change (Packed.stream (tail w) (draws (table L w))).get _ _ = _ ↔ _
  rw [Packed.fields]
  constructor
  · rintro ⟨r,j,pre,eq⟩
    rw [full] at pre
    exact ⟨r,responseWords+j,pre,eq⟩
  rintro ⟨r,j,pre,eq⟩
  refine ⟨r,j,?_,eq⟩
  rw [full]
  apply pre.trans
  apply List.IsPrefix.filterMap
  rw [scanned,scanned,Nat.add_comm responseWords j,List.range_add,List.map_append]
  exact List.prefix_append _ _


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
