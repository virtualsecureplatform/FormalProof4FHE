module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecRows

@[expose] public section
/-! Return only a singleton list-decoding result. The search takes
the database, public statement, samples and first answer vector. It never
uses the claimed targets to break a tie. -/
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

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}
variable {i : Fin 6} {r : Route (plan (E := K) liveRoots a i)}
    (api : Backend) (f : Feed) (b : Registry) (arg : Public) (pf : Proof)
    (src : Source Response r)


def oneRowSet (u : Finset (BaseTable i)) : Option (List Raw) :=
  match u.toList with
  | [x] => some (rows x)
  | _ => none

theorem oneRowSet_iff (u : Finset (BaseTable i)) (msg : List Raw) :
    oneRowSet u = some msg ↔ ∃ x, u = {x} ∧ rows x = msg := by
  simp only [oneRowSet,← Finset.toList_eq_singleton_iff]
  cases u.toList with
  | nil => simp
  | cons x xs => cases xs <;> simp

def observedWord (a : Setup) (i : Fin 6) : BaseWord i :=
  base b (plan (E := K) liveRoots a i) arg.root

def candidates (a : Setup) (i : Fin 6) (z : Samples i K) :=
  chosen liveRoots a i (observedWord b arg a i) z
    ((pf.rounds.val.headD empty).response (plan (E := K) liveRoots a i))

def decodeAt : Option (List Raw) :=
  (Packet.points src api f (beginAt api b.rest arg)).bind fun z =>
    oneRowSet (candidates b arg pf a i z)

theorem decodeAt_iff (msg : List Raw) :
    decodeAt api f b arg pf src = some msg ↔
      ∃ z, Packet.points src api f (beginAt api b.rest arg) = some z ∧
        ∃ x, candidates b arg pf a i z = {x} ∧ rows x = msg := by
  simp only [decodeAt,Option.bind_eq_some_iff,oneRowSet_iff]

theorem singleton_extract (z : Samples i K) (x : BaseTable i)
    (eq : candidates b arg pf a i z = {x}) :
    extract liveRoots a i (observedWord b arg a i) z
      ((pf.rounds.val.headD empty).response (plan (E := K) liveRoots a i)) = some x := by
  unfold extract
  split
  · rename_i h
    have mem : h.choose ∈ candidates b arg pf a i z := h.choose_spec
    exact congrArg some (mem_singleton.mp (eq ▸ mem : h.choose ∈ ({x} : Finset _)))
  · rename_i h
    exact False.elim (h (show (candidates b arg pf a i z).Nonempty by rw [eq]; simp))

theorem decodeAt_found (ok : preflight r arg pf) :
    (packet r arg pf).found src api f arg.role b ↔
      ∃ msg, decodeAt api f b arg pf src = some msg ∧
        exactClaims api f b.rest msg arg pf src := by
  have start : (packet r arg pf).start api.hash b.rest arg.role = beginAt api b.rest arg := by
    rw [Packet.start,header ok]
    rfl
  constructor
  · rintro ⟨z,hz,x,choice,_,claim⟩
    refine ⟨rows x,(decodeAt_iff _ _ _ _ _ _ _).mpr ⟨z,start ▸ hz,x,choice,rfl⟩,
      (accurate_iff api f b.rest _ arg pf src ok).mp ?_⟩
    rw [source_rows]
    have mem : x ∈ candidates b arg pf a i z :=
      (show candidates b arg pf a i z = {x} from choice).symm ▸ mem_singleton_self _
    exact ⟨claim,z,hz,(valid_embed (a := a) (i := i) (g := liveRoots) mem).2⟩
  rintro ⟨msg,h,claim⟩
  obtain ⟨z,hz,x,choice,rfl⟩ := (decodeAt_iff _ _ _ _ _ _ _).mp h
  have truth := (accurate_iff api f b.rest _ arg pf src ok).mpr claim
  rw [source_rows] at truth
  exact ⟨z,start.symm ▸ hz,x,choice,singleton_extract b arg pf z x choice,truth.1⟩

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
