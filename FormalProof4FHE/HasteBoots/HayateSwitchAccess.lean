module
public import FormalProof4FHE.HasteBoots.HayateSwitchVerifier
public import FormalProof4FHE.HasteBoots.HayateWideAfter

@[expose] public section
/-! Describe each oracle access by a decision tree using at most
one query. Both the field prefix and the optional continuation use that
one response. All verifier computations below work for arbitrary such
interfaces. -/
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


open HayateWide (Reads)

variable {A Y : Type}

def Cursor.total (s : Cursor) := s.queries.length + s.draws.length

structure Access (A Y : Type) where
  digest : Bytes → Reads A Y Digest
  challenge : Digest → Reads A Y (Response × Response)
  hash_cost : ∀ w k, (digest k).cost w ≤ 1
  draw_cost : ∀ w k, (challenge k).cost w ≤ 1

namespace Access
variable (I : Access A Y)

def hash (w : A → Y) : Hash := fun k => (I.digest k).result w

def api (w : A → Y) := backend (I.hash w)

def coins (w : A → Y) : Feed :=
  ⟨fun d => ((I.challenge d).result w).1,fun d => ((I.challenge d).result w).2⟩

def many : List Bytes → Reads A Y (List Digest)
  | [] => .done []
  | x::xs => (I.digest x).bind fun a => (many xs).bind fun v => .done (a::v)

@[simp] theorem digests (w : A → Y) (xs : List Bytes) :
    (I.many xs).result w = xs.map (I.hash w) := by
  induction xs <;> simp [many,Reads.result, *]; rfl

theorem many_cost (w : A → Y) (xs : List Bytes) :
    (I.many xs).cost w ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have := I.hash_cost w x
    simp only [many,Reads.cost_bind,Reads.cost,List.length_cons]
    omega

def frames (s : Cursor) : List Frame → Reads A Y Cursor
  | [] => .done s
  | x::xs =>
    let k := chain s.state x.tag x.data
    (I.digest k).bind fun v => frames ⟨v,s.queries ++ [k],s.draws⟩ xs

theorem frames_ok (w : A → Y) (s : Cursor) (xs : List Frame) :
    (I.frames s xs).result w = Cursor.feed (I.hash w) s xs ∧
    (I.frames s xs).cost w + s.total ≤ (Cursor.feed (I.hash w) s xs).total := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,Nat.zero_add _ |>.le⟩
  | cons x xs ih =>
    let k := chain s.state x.tag x.data
    have head := I.hash_cost w k
    have step := ih ⟨I.hash w k,s.queries ++ [k],s.draws⟩
    simp only [frames,Reads.result_bind,Reads.cost_bind,Cursor.feed]
    refine ⟨step.1,?_⟩
    change (I.digest k).cost w + (I.frames ⟨I.hash w k,s.queries ++ [k],s.draws⟩ xs).cost w +
      s.total ≤ (Cursor.feed (I.hash w) ⟨I.hash w k,s.queries ++ [k],s.draws⟩ xs).total
    have prev := step.2
    simp only [Cursor.total,List.length_append,List.length_singleton] at prev ⊢
    omega

end Access


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
