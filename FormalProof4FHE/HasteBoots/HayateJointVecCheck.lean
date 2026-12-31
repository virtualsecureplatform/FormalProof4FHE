module
public import FormalProof4FHE.HasteBoots.HayateJointSeedLimit
public import FormalProof4FHE.HasteBoots.HayateJointDirectoryRun

@[expose] public section
/-! Check the projected directory, seed and vector opening for
either role. Every normal success yields an issued packet with the
same physical row layout, point, target vector, and exact cursor. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay PublicCoin HayateDesign NativeFields
open WhirMultiProof (Raw baseValue)
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Rust (Vec Round elems takeN)
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1024

namespace Vectors
variable {a : Setup} {i : Fin 6} {w : Fin 1024} {p q : Plan K}

open WhirTableSlots (Tables)
open HayatePayload (Stream)
open Verifier (P Sent)
variable {t cap dense : ℕ}

open Circuit.Replay (PacketAt)
open Verifier (mainTail)

def index (role : Bool) : Fin 6 := if role then 2 else 0

def check (api : Backend) (f : Feed) (rest : SetupTail) (a : Setup)
    (role : Bool) (cap : ℕ) (fit : cap < 2^64) (d : Pending t w) (pf : Proof) : Outcome :=
  if h : Dimensions d pf cap then
    if Directory.resolve (tables d pf) h.valid fit api.hash then
      verify api f rest a role h.claim pf.authentication
    else .reject
  else .reject

def encoded (api : Backend) (f : Feed) (rest : SetupTail) (a : Setup)
    (role : Bool) (cap : ℕ) (fit : cap < 2^64) (d : Pending t w) (bs : Bytes) :=
  ((parse bs).map (check api f rest a role cap fit d)).getD .reject

variable {api : Backend} {f : Feed} {rest : SetupTail} {d : Pending t w} {pf : Proof}
    {role : Bool} {fit : cap < 2^64} {s : Cursor} {bs : Bytes}

theorem encoded_iff :
    encoded api f rest a role cap fit d bs = .done s ↔
    ∃ pf, codec.read bs = some (pf,[]) ∧ check api f rest a role cap fit d pf = .done s := by
  simp only [encoded,← parse_iff]
  cases parse bs <;> simp

theorem check_iff :
    check api f rest a role cap fit d pf = .done s ↔
      ∃ h : Dimensions d pf cap, Directory.resolve (tables d pf) h.valid fit api.hash ∧
      verify api f rest a role h.claim pf.authentication = .done s := by
  unfold check
  split
  · next h =>
      split
      · next r => exact ⟨fun e => ⟨h,r,e⟩,fun ⟨_,_,e⟩ => e⟩
      · next r => exact ⟨(by intro e; cases e),fun ⟨_,g,_⟩ => (r g).elim⟩
  · next h => exact ⟨(by intro e; cases e),fun ⟨g,_⟩ => (h g).elim⟩

def target (h : Dimensions d pf cap) (i : Fin 6) : PacketAt.Output i :=
  ⟨w.val+1,h.layout,elems _ d.point.val,elems _ pf.targets.val⟩

def registered (d : Pending t w) (pf : Proof) (dense : ℕ) :=
  (∀ x ∈ d.pre, TranscriptFrame.Valid x) ∧
    ∀ fit, Verifier.announced dense d.pre (tables d pf) fit d.point

theorem issue (h : Dimensions d pf cap) (ann : registered d pf dense)
    (pass : verify api f rest a role h.claim pf.authentication = .done s) :
    ∃ p : PacketAt a (index role), p.sent dense (tables d pf) cap ∧
      p.target = target h (index role) ∧ p.raw.verify api f rest = .done s := by
  cases role with
  | false =>
    let tail := Route.last (P a 1)
    change verifyAt (switchSource liveRoots a) (keyFormat liveRoots a) _ _ _ false _ _ = _ at pass
    rw [verifyAt_eq (switchSource liveRoots a) (keyFormat liveRoots a)] at pass
    split at pass
    · next shape =>
        exact ⟨.key (packet 0 tail h.claim pf.authentication),
          h.sent shape (ann.2 _) (h.frames shape ann.1),rfl,pass⟩
    contradiction
  | true =>
    change verifyAt (rotateSource liveRoots a) (mainFormat liveRoots a) _ _ _ true _ _ = _ at pass
    erw [verifyAt_eq (tail := mainTail a) (rotateSource liveRoots a) (mainFormat liveRoots a)] at pass
    split at pass
    · next shape =>
        exact ⟨.main (packet 2 (mainTail a) h.claim pf.authentication),
          h.sent shape (ann.2 _) (h.frames shape ann.1),rfl,pass⟩
    contradiction

theorem accepted (pass : encoded api f rest a role cap fit d bs = .done s)
    (ann : ∀ pf, codec.read bs = some (pf,[]) → registered d pf dense) :
    ∃ pf, codec.read bs = some (pf,[]) ∧ ∃ h : Dimensions d pf cap,
      Directory.resolve (tables d pf) h.valid fit api.hash ∧
      ∃ p : PacketAt a (index role), p.sent dense (tables d pf) cap ∧
      p.target = target h (index role) ∧ p.raw.verify api f rest = .done s := by
  obtain ⟨pf,dec,check⟩ := encoded_iff.mp pass
  obtain ⟨h,ok,done⟩ := check_iff.mp check
  exact ⟨pf,dec,h,ok,issue h (ann pf dec) done⟩

end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
