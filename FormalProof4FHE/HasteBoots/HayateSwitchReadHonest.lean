module
public import FormalProof4FHE.HasteBoots.HayateSwitchReadForest

@[expose] public section
/-! Collect every preimage of a full honest tree and of the
successful verification into one receipt. Its budget includes the builder,
the recursive verifier and a second pass to record the true answers. -/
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

open HayateGoldSix NativeFields Plan

variable {b : Registry} {H : Hash} {names : Names} {f : Feed} {style : Metadata}
    {s : Cursor} {d : ℕ} {p q : Plan K}
namespace Honest



open HayateWide (Reads)
variable {A Y X : Type} {a : Setup} (I : Access A Y)
    {w : A → Y} {c : Case a} {rest : SetupTail}

theorem built (w : A → Y) (a : Setup) (i : Fin 6) (msg : BaseTable i) :
    let run := build (columns a i msg) I (stage i).N.log2 1
    run.result w = ([commit (I.hash w) a i msg],keys (I.hash w) a i msg) ∧
    run.cost w ≤ (keys (I.hash w) a i msg).length := by
  have h := build_ok (columns a i msg) I w (stage i).N.log2 1
  rw [single] at h
  exact h

def builder : Case a → Reads A Y (List Digest × List Bytes)
  | .inl (msg,_) => build (columns a 0 msg) I (stage 0).N.log2 1
  | .inr (msg,_) => build (columns a 2 msg) I (stage 2).N.log2 1

theorem builder_ok (w : A → Y) (c : Case a) :
    ((builder I c).result w).2 = c.calls (I.hash w) ∧
      (builder I c).cost w ≤ (c.calls (I.hash w)).length := by
  unfold Case at c
  cases c with
  | inl t =>
    obtain ⟨msg,pf⟩ := t
    exact ⟨congrArg Prod.snd (built I w a 0 msg).1,(built I w a 0 msg).2⟩
  | inr t =>
    obtain ⟨msg,pf⟩ := t
    exact ⟨congrArg Prod.snd (built I w a 2 msg).1,(built I w a 2 msg).2⟩

def archiveRun (rest : SetupTail) (c : Case a) : Reads A Y Receipt :=
  (I.verifier rest c.proof).bind fun out =>
    match out with
    | .done s => (builder I c).bind fun built => I.capture (s.record built.2)
    | _ => .done Access.blank

attribute [local irreducible] Case.calls builder Access.capture Access.verifier

set_option maxHeartbeats 250000 in
theorem collected {enc : X ↪ Bytes}
    (done : c.proof.verify (I.api w) (I.coins w) rest = .done s)
    (same : c.rooted (I.hash w)) (domain : (s.record (c.calls (I.hash w))).inRange enc) :
    executed enc rest ((archiveRun I rest c).result w) (I.api w) (I.coins w) c ∧
      (archiveRun I rest c).cost w ≤ 4217913 := by
  have cost := I.accepted_cost (pf := c.proof) done
  obtain ⟨eq,le⟩ := builder_ok I w c
  obtain ⟨cursor,correct,cap⟩ := I.capture_ok (s.record (c.calls (I.hash w))) w
  have small : (s.queries ++ c.calls (I.hash w)).length ≤ 2108945 :=
    full_cost (c := c) (api := I.api w) done
  have tree := c.bound (I.hash w)
  simp only [archiveRun,Reads.result_bind,Reads.cost_bind,Access.verify,done,eq]
  constructor
  · refine ⟨s,done,same,?_⟩
    rw [cursor]
    exact ⟨rfl,List.Perm.refl _,domain,correct⟩
  · have upper : (I.capture (s.record (c.calls (I.hash w)))).cost w ≤ 2108945 :=
      cap.trans small
    exact (Nat.add_le_add cost (Nat.add_le_add (le.trans (Nat.le_sub_one_of_lt tree)) upper)).trans
      (by decide +kernel : 11817 + (2^21 - 1 + 2108945) ≤ 4217913)

end Honest

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
