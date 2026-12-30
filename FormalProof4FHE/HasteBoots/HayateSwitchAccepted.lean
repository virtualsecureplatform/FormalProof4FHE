module
public import FormalProof4FHE.HasteBoots.HayateSwitchDecoded
public import FormalProof4FHE.HasteBoots.HayateSwitchJoint

@[expose] public section
/-! An accepted execution returns its ordered challenge names and a list of
hash inputs. A public log may include other calls, for example the
precomputation of a commitment. Its entries must cover every call in
that execution. -/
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


def Cursor.names (s : Cursor) : Names :=
  fun i => s.draws[i.val]?.getD 0

def Covers (enc : X ↪ Bytes) (l : Log X) (H : Hash) (s : Cursor) :=
  ∀ k ∈ s.queries, ∃ x, enc x = k ∧ ⟨x,H k⟩ ∈ l

def accepted (enc : X ↪ Bytes) (rest : SetupTail) (names : Names) (l : Log X)
    (api : Backend) (f : Feed) (pf : Decoded a) :=
  ∃ s, pf.verify api f rest = .done s ∧ names = s.names ∧ Covers enc l api.hash s

variable {enc : X ↪ Bytes} {rest : SetupTail} {names : Names} {l : Log X}
    {api : Backend} {f : Feed} {pf : Decoded a} {d : Memory X} {s : Cursor} {H : Hash}

def frozen (enc : X ↪ Bytes) (rest : SetupTail) (d : Memory X) (free : d.CollisionFree) :=
  Registry.fromCache rest (cache enc d) ((HayateDatabase.free enc d).mp free)

/-- The hash answers used in an accepted execution are the actual answers
if the returned log agrees with the random function. -/
theorem Covers.true_hash {h : HayatePurification.Hash X}
    (calls : Covers enc l H s) (valid : agrees l h) (x : X) (mem : enc x ∈ s.queries) :
    h x = H (enc x) := by
  obtain ⟨y,eq,ok⟩ := calls _ mem
  have same := enc.injective eq
  subst y
  exact (HayateConsistency.actual l h).mp valid _ ok

theorem Covers.backed (calls : Covers enc l H s) (log : seen l d) (free : d.CollisionFree) :
    Backed (frozen enc rest d free) H s.names s := by
  constructor
  · intro k hk
    obtain ⟨x,rfl,mem⟩ := calls k hk
    have eq : cache enc d (enc x) = some (H (enc x)) :=
      (HayateDatabase.atKey enc d x).trans (log _ mem)
    have hash : (frozen enc rest d free).hash (enc x) = H (enc x) :=
      congrArg (fun o => o.getD 0) eq
    exact ⟨eq.trans (congrArg some hash.symm),hash⟩
  · intro i u hi lt
    simp only [Cursor.names,hi,Option.getD_some]

theorem accepted.report (pass : accepted enc rest names l api f pf)
    (log : seen l d) (free : d.CollisionFree) :
    Report (frozen enc rest d free) api.hash names (pf.verify api f rest) := by
  obtain ⟨u,h,rfl,calls⟩ := pass
  rw [h]
  exact calls.backed log free

theorem accepted.or_charge (pass : accepted enc rest names l api f pf)
    (log : seen l d) (free : d.CollisionFree) :
    pf.found api f (frozen enc rest d free) ∨
    charged a (frozen enc rest d free) f.first names := by
  by_cases ok : pf.found api f (frozen enc rest d free)
  · exact .inl ok
  exact .inr (Decoded.sound (pass.report log free) ok)

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
