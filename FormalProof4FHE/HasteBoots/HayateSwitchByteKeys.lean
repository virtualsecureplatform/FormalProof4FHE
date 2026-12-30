module
public import FormalProof4FHE.HasteBoots.HayateSwitchKeyBounds
public import FormalProof4FHE.HasteBoots.HayateByteDomain

@[expose] public section
/-! A single byte-string domain. Exactly the raw XOF preimages
are distinguished. Each other bounded byte string, malformed or otherwise,
appears once. The bound can be increased arbitrarily. -/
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

open Registry (shakeInput shake_inj)
variable {L : ℕ} {s : Cursor} {rest : SetupTail} {api : Backend} {f : Feed}

abbrev Key (L : ℕ) := HayateWire.Bounded (2^27+L)
abbrev Other (L : ℕ) := {x : Key L // ∀ d, contents x ≠ shakeInput d}
abbrev Address (L : ℕ) := Digest ⊕ Other L

def enc (L : ℕ) : Other L ↪ Bytes :=
  ⟨fun x => contents x.val,fun _ _ eq => Subtype.ext (HayateFramed.uniqueBytes eq)⟩

theorem on_right (k : Bytes) (len : k.length ≤ 2^27+L) (disjoint : ∀ d, k ≠ shakeInput d) :
    ∃ x, enc L x = k := by
  let x := HayateByteDomain.bounded k len
  have eq : contents x = k := List.ofFn_get k
  exact ⟨⟨x,fun d => (fun h => disjoint d (eq.symm.trans h))⟩,eq⟩

instance : Nonempty (Other L) := by
  obtain ⟨x,_⟩ := on_right (L := L) [] (Nat.zero_le _) (fun _ h => by
    have len := congrArg List.length h
    simp [shakeInput] at len)
  exact ⟨x⟩

theorem draw_length (d : Digest) : (shakeInput d).length ≤ 2^27+L := by
  have tag : (utf8 "hayate/prs/draw/v1").length = 18 := by decide +kernel
  simp only [shakeInput,List.length_append,List.length_ofFn,tag]
  omega

def key (L : ℕ) : Address L → Key L
  | .inl d => HayateByteDomain.bounded (shakeInput d) (draw_length d)
  | .inr x => x.val

theorem left (d : Digest) : contents (key L (.inl d)) = shakeInput d := List.ofFn_get _

theorem unique (L : ℕ) : Function.Bijective (key L) := by
  constructor
  · rintro (d|x) (e|y) eq
    · have h := congrArg contents eq
      rw [left,left] at h
      exact congrArg Sum.inl (shake_inj h)
    · exact False.elim (y.property d ((congrArg contents eq).symm.trans (left _)))
    · exact False.elim (x.property e ((congrArg contents eq).trans (left _)))
    exact congrArg Sum.inr (Subtype.ext eq)
  intro x
  by_cases h : ∃ d, contents x = shakeInput d
  · obtain ⟨d,h⟩ := h
    exact ⟨.inl d,HayateFramed.uniqueBytes ((left _).trans h.symm)⟩
  exact ⟨.inr ⟨x,fun d eq => h ⟨d,eq⟩⟩,rfl⟩

def index (L : ℕ) : Address L ≃ Key L := Equiv.ofBijective _ (unique L)

theorem covered {pf : Decoded a} (L : ℕ) (ok : Size.Proper rest)
    (done : pf.verify api f rest = .done s) : s.inRange (enc L) :=
  fun k hk => on_right _ ((Size.bounded ok done k hk).trans (Nat.le_add_right _ _))
    (separate done k hk)

theorem full_range {c : Honest.Case a} (L : ℕ) (ok : Size.Proper rest)
    (done : c.proof.verify api f rest = .done s) :
    (s.record (c.calls api.hash)).inRange (enc L) := by
  intro k hk
  rcases List.mem_append.mp hk with m|m
  · exact covered L ok done k m
  exact on_right _ ((Size.Fits.builder api.hash c k m).trans (Nat.le_add_right _ _))
    ((c.quiet api.hash).no_draw k m)


end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
