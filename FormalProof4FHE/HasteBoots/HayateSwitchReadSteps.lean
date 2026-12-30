module
public import FormalProof4FHE.HasteBoots.HayateSwitchReadAuth
public import FormalProof4FHE.HasteBoots.HayateSwitchReadHeader

@[expose] public section
/-! Decision trees for chaining frames, drawing challenges and
authenticating sparse openings. A successful computation pays at most
the increment in the verifier's cursor. -/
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

namespace Access
variable (I : Access A Y)


def Runnable (run : (A → Y) → Cursor → Outcome) :=
  ∀ s, ∃ z : Reads A Y Outcome, ∀ w, z.result w = run w s ∧
    ∀ t, run w s = .done t → z.cost w + s.total ≤ t.total

variable {I : Access A Y} {X : Type}

theorem test (result : Prop) :
    Runnable (A := A) (Y := Y) (fun _ s => if result then .done s else .reject) := by
  intro s
  refine ⟨.done (if result then .done s else .reject),fun w => ⟨rfl,?_⟩⟩
  intro t pass
  split at pass
  · cases pass; exact (Nat.zero_add _).le
  contradiction

theorem feed (xs : List Frame) {run : (A → Y) → Cursor → Outcome} (tail : Runnable run) :
    Runnable (fun w s => run w (Cursor.feed (I.hash w) s xs)) := by
  choose code spec using tail
  intro s
  refine ⟨(I.frames s xs).bind code,?_⟩
  intro w
  obtain ⟨eq,le⟩ := I.frames_ok w s xs
  rw [Reads.result_bind,Reads.cost_bind,eq]
  refine ⟨(spec _ w).1,?_⟩
  intro t pass
  have cost := (spec _ w).2 t pass
  omega

def branch (f : Feed) (read : Response → Option X) (s : Cursor)
    (k : X → Cursor → Outcome) : Outcome :=
  match f.get read s.state with
  | none => .dry s.ask
  | some x => k x s.ask

theorem draw_at {read : Response → Option X} {k : (A → Y) → X → Cursor → Outcome}
    (tail : ∀ x, Runnable (fun w => k w x)) :
    Runnable (fun w s => branch (I.coins w) read s (k w)) := by
  unfold Runnable at tail
  choose code spec using tail
  intro s
  refine ⟨(I.challenge s.state).bind (fun r =>
    match (read r.1).or (read r.2) with
    | none => .done (.dry s.ask)
    | some x => code x s.ask),?_⟩
  intro w
  rw [Reads.result_bind,Reads.cost_bind]
  simp only [branch,coins,Feed.get]
  split
  · exact ⟨rfl,fun _ h => by contradiction⟩
  · rename_i x _
    refine ⟨(spec x _ w).1,?_⟩
    intro t pass
    have cost := (spec x _ w).2 t pass
    have one := I.draw_cost w s.state
    have inc : s.ask.total = s.total + 1 := by simp [Cursor.ask,Cursor.total,add_assoc]
    omega

theorem draw {read : Response → Option X} {k : (A → Y) → X → Cursor → Outcome}
    {xs : List Frame} (tail : ∀ x, Runnable (fun w => k w x)) :
    Runnable (fun w s => sample (I.hash w) (I.coins w) s xs read (k w)) :=
  feed (I := I) xs (draw_at (I := I) (read := read) tail)

theorem auth_step {fmt : Format p} {op : Sparse} {root : Digest} {γ : Fin p.d → K}
    {ids : p.Draws} {k : (A → Y) → (p.Col → K) → Cursor → Outcome}
    (tail : ∀ y, Runnable (fun w => k w y)) :
    Runnable (fun w s => inspectColumns (I.api w) fmt root op γ ids s (k w)) := by
  let y := fmt.observe op ids γ
  choose code spec using tail y
  intro s
  refine ⟨(I.auth fmt op root ids).bind (fun v =>
    match v with
    | none => .done .reject
    | some keys => code (s.record keys)),?_⟩
  intro w
  rw [Reads.result_bind,Reads.cost_bind,I.auth_eq]
  simp only [inspectColumns]
  cases ok : fmt.authenticate (I.api w) op root ids
  · exact ⟨rfl,fun _ h => by contradiction⟩
  · rename_i keys
    refine ⟨(spec _ w).1,?_⟩
    intro t pass
    have prev := (spec _ w).2 t pass
    dsimp only
    have cost := I.auth_cost ok
    have inc : (s.record keys).total = s.total + keys.length := by
      simp only [Cursor.record,Cursor.total,List.length_append]; omega
    omega

end Access


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
