module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadPacket

@[expose] public section
/-! Both accepted vector formats admit all their exact query addresses whenever the BatchFold seed fits. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open InputIndexedOracle (Byte)
open HayateGoldSix (K)
open NativeTranscript (utf8)
open Verifier (P)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
namespace ByteOracle.Xof.Deferred.Packed.Adaptive.Range
variable {L n d : ℕ} {i : Fin 6} {a : Setup} {p q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor} {api : Backend} {f : Feed} {rest : SetupTail}
    {H : Wire.Hash} {keys : List Bytes} {root : Digest}

variable {width : Fin 1024} {t cap : ℕ} {role : Bool} {fit : cap < 2^64}
    {c : Vectors.Claim width} {pf : Vectors.Proof} {pending : Vectors.Pending t width}

theorem role_keys (key : ∃ j, enc L j = c.key)
    (h : Vectors.verify api f (Parameters.tail a) a role c pf.authentication = .done s) :
    writable L s.queries := by
  obtain ⟨opening,sub,pass⟩ := (Vectors.accepts ..).mp h
  have good := Parameters.proper a
  cases role
  · simp only [Vectors.submit,Bool.false_eq_true,ite_false] at sub
    split at sub
    · cases Option.some.inj sub
      exact packet _ (switchSource liveRoots a) (keyFormat liveRoots a) (api := api) (f := f)
        (role := false) (Size.valid a).1 good key pass
    contradiction
  simp only [Vectors.submit,ite_true] at sub
  split at sub
  · cases Option.some.inj sub
    exact packet _ (rotateSource liveRoots a) (mainFormat liveRoots a) (api := api) (f := f)
      (role := true) (Size.valid a).2 good key pass
  contradiction

theorem checked (key : ∃ j, enc L j = Seed.key pending.pre (Vectors.payload pending pf))
    (h : Vectors.check api f (Parameters.tail a) a role cap fit pending pf = .done s) :
    writable L s.queries := by
  obtain ⟨_,_,done⟩ := Vectors.check_iff.mp h
  exact role_keys (pf := pf) key done

end ByteOracle.Xof.Deferred.Packed.Adaptive.Range

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
