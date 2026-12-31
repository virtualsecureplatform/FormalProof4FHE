module
public import FormalProof4FHE.HasteBoots.HayateJointNativeBinding

@[expose] public section
/-! Executable variable sampler for verify_point.
Every successful path is uniquely determined by the proof
polynomials, input transcript and oracle. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

structure Played where
  point : List Sextic
  next : Transcript
  readers : List Reader

def play (W : World) : ℕ → Transcript → List (Sextic × Sextic) → Option Played
  | _,start,[] => some ⟨[],start,[]⟩
  | i,start,pair::ps => do
    let post := HayateRustChannel.offered start channel i pair
    let z ← sample W post channel.alpha
    let a ← play W (i+1) (resumeAt W z) ps
    return ⟨reply z.values :: a.point,a.next,ask post channel.alpha z :: a.readers⟩

theorem plays (run : HayateRustBatch.Batch W j s ps as t xs) :
    play W j s ps = some ⟨as,t,xs⟩ := by
  induction run with
  | nil => rfl
  | @cons i s ps as t xs pair z read tail ih =>
    have h : sample W (HayateRustChannel.offered s channel i pair) channel.alpha =
        some z := read
    rw [play]
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
    exact ⟨z,h,_,ih,rfl⟩

theorem played {a : Played} (run : play W j s ps = some a) :
    HayateRustBatch.Batch W j s ps a.point a.next a.readers := by
  induction ps generalizing j s a with
  | nil =>
    rw [play] at run
    cases Option.some.inj run
    exact .nil _ _
  | cons pair ps ih =>
    rw [play] at run
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨z,read,b,play,rfl⟩ := run
    exact .cons pair z read (ih play)

theorem play_iff : play W j s ps = some ⟨as,t,xs⟩ ↔
    HayateRustBatch.Batch W j s ps as t xs := ⟨fun h => played h,plays⟩

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
