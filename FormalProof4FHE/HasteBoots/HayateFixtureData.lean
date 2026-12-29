module
public import FormalProof4FHE.HasteBoots.HayateFixtureOrder
public import FormalProof4FHE.HasteBoots.HayateFrameCheck

@[expose] public section
/-!
# The public part of an exported run

The outer transport supplies the two role statements, positions,
header, commitments, setup and a separate list of gate arguments
and outputs. These checks compare the two accounts. They do not
establish that the transport was produced by a particular binary.
-/
namespace FormalProof4FHE.HasteBoots.HayateFixtureData

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open TranscriptFrame (Frame)
open HayateLocations (Version)
open HayateParentBytes (Primary Secondary direct name secondary firstBorrow lastBorrow
  readMain readKey)
open HayateSetupBytes (Roots roots expected)
open HayateParentRoots (rotation switching)
open HayateFrameCheck (GateIO)
open HayatePayload (atSlot)
open HayatePublicClaim (validated repeated)
open HayateStatementWords (sent value)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
set_option maxHeartbeats 2100000
set_option maxRecDepth 24500

structure Data (k : ℕ) where
  digest : Digest
  setup : Input
  frames : List (Frame × ℕ)
  gates : Fin k → GateIO
  main : List Digest
  key : List Digest
  header : Input
  rejected : List ℕ

structure Contents (v : Version) (k : ℕ) where
  x : Primary v k
  y : Secondary v k
  front : Roots 2
  back : Roots 12
  profile : Protocol16BlowupProfile
  start : ℕ

variable {v : Version} {k : ℕ} (b : Data k)

def Data.stream := b.frames.map Prod.fst
def Data.positions := b.frames.map fun p => (p.1.label,p.2)

def trailer (v : Version) (n : ℕ) (fit : n < 2^64) (label : String) : Option (Roots n) :=
  if direct v k then HayatePayload.get b.stream label 0 (roots n fit) id else some 0

theorem late (n : ℕ) (fit : n < 2^64) (label : String) (a : Roots n) :
    trailer b v n fit label = some a ↔
    if direct v k then atSlot b.stream label 0 = some ((roots n fit).encode a) else a = 0 := by
  unfold trailer
  split
  · simp only [HayatePayload.found,id_eq,exists_eq_right]
  exact Option.some.injEq _ _ |>.to_iff.trans eq_comm

variable (r : Contents v k)

def agrees : Bool :=
  (b.setup == expected b.digest r.x.1) &&
  HayateFrameCheck.accept r.x r.y b.gates &&
  (rotation r.x r.front == b.main) &&
  (switching r.y r.back == b.key)

def Same :=
  b.setup = expected b.digest r.x.1 ∧
  validated r.x ∧ repeated r.x r.y ∧
  (∀ i, sent v (r.x.2.2.1 i).1 (b.gates i).1 ∧ value (r.x.2.2.1 i).2 = (b.gates i).2) ∧
  rotation r.x r.front = b.main ∧ switching r.y r.back = b.key

theorem agreement : agrees b r = true ↔ Same b r := by
  simp only [agrees,Same,Bool.and_eq_true,beq_iff_eq,HayateFrameCheck.compare,and_assoc]

def Matches (small : k ≤ 1024) :=
  atSlot b.stream (name v k) 0 = some ((HayateParentBytes.rotation v k small).encode r.x) ∧
  atSlot b.stream (secondary v k) 0 = some ((HayateParentBytes.key v k small).encode r.y) ∧
  (if direct v k then atSlot b.stream firstBorrow 0 = some ((roots 2 (by decide)).encode r.front)
    else r.front = 0) ∧
  (if direct v k then atSlot b.stream lastBorrow 0 = some ((roots 12 (by decide)).encode r.back)
    else r.back = 0) ∧
  HayateFixtureOrder.Matches v k b.digest b.header b.positions b.rejected r.profile r.start ∧
  Same b r

end FormalProof4FHE.HasteBoots.HayateFixtureData
