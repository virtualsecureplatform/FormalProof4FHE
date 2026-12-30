module
public import FormalProof4FHE.HasteBoots.HayateSwitchChain
public import FormalProof4FHE.HasteBoots.HayateSwitchConditioned

@[expose] public section
/-! From registered hash-chain inputs to phase-separated quantum replay.
Only the chain for a reached prefix needs to be recorded. The commitment
metadata can depend on the proof submitted by the adversary. -/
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

variable {Y S X : Type} [Fintype Y] [Fintype X] [Nonempty X] {D R : ℕ}
variable {M : Type*} {k : Bool → Dialogue Y D R}

namespace Registry

variable (b : Registry) (code : ∀ r, Codec S (k r))
    (style : M → S) (play : M → (Dialogue.send k).Play)

def names : (Dialogue.send k).Names Digest M where
  play := play
  name m t := b.run t.1 ((code t.1).frames (style m) t.2)
  valid m t := (code t.1).valid (style m) t.2 ∧
    b.Recorded t.1 ((code t.1).frames (style m) t.2)
  phase m t u v ht hv eq := by
    obtain ⟨_,same⟩ := b.binding ht.2 hv.2 eq
    exact Nat.succ.inj (((code t.1).count (style m) t.2).symm.trans
      ((congrArg calls same).trans ((code v.1).count (style u) v.2)))
  unique f m t u v ht hv eq ct cv := by
    obtain ⟨x,t⟩ := t
    obtain ⟨y,v⟩ := v
    obtain ⟨role,same⟩ := b.binding ht.2 hv.2 eq
    change x = y at role
    subst y
    exact congrArg (Sigma.mk x)
      ((code x).recover (f ∘ b.run x) (style m) t (style u) v ht.1 hv.1 same ct cv)

def shakeInput (d : Digest) := utf8 "hayate/prs/draw/v1" ++ List.ofFn d

theorem shake_inj : Function.Injective shakeInput :=
  fun _ _ eq => List.ofFn_injective (List.append_cancel_left eq)

end Registry

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
