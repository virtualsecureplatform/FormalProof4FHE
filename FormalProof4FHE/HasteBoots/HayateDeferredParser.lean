module
public import FormalProof4FHE.HasteBoots.HayateDeferredStages

@[expose] public section
/-!
# Constructing sparse requests from the two transcripts

The only public inputs here are the role, number of gates, matrix
context and row plan. The parser derives the sparse dimensions,
addresses, matrix coefficients, submitted values and stage order.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeferredParser

open InputIndexedOracle (Input Byte)
open NativeTranscript (utf8)
open TranscriptFrame (Frame decodeAll)
open NativePrefixCodec (Codec usize fixed product readCount)
open NativeUsizeMessage (Usize)
open NativeExactCodec (read)
open WhirMultiProof (Raw raw array baseValue)
open WhirProofBytes (word)
open HayateLeaves (Sextic decode)
open HayateGoldSix (K basis)
open HayateProfiles (Tape)
open HayateHistory (Page)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


open HayateMessageBytes (tuple extension)
open HayatePayload (Stream child parent fields atSlot get found collect collected prefixed ordinal)
open HayateMessageRead (Supplied supplied both both_eq pair_eq whenReady ready mask masked slots)
open NativeByteCodec (digest)
open NativeRootMessage (Digest)
open WhirProofBytes (index Vec Index)
open NativePrefixCodec (vector)
open HayateOpeningScript (Replies)
open HayateBatchFold (Requests)
open HayateBatchScript (Batch bill)
open HayateBatchPrefix (visible)
open HayateStageMessages (published)
open HayateWhirMessages (atTime)
open HayateReadRows (Plan)
open HayateReadBatch (stage)
open HayateStagePrefix (Size)
open HayateOpeningMessages (lift plain)
open HayateAnnouncements (Body Lift Plain)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirEnvelope (optional)
open HayateBase (up)
open HayateAtomic (F)

open HayateDeferredBytes (Question Questions Tables Evaluations Transforms)
open HayateMatrix (Point Table)
open WhirSharedSumcheck (dot)
open WhirAuxLinear (combine)
open Finset
open HayateDeferredWeights (coefficient)
variable {r : ℕ}
open HayateReadOpening (Entry)

open HayateDeferredOrder (Column Stage Stages)
open HayateDeferredBytes (Layout)
open HayateDeferredWeights (point)
variable {p : Plan r}

open HayateDeferredLayout (Source QueryOK Fits Values sub item empty readSource)

open HayateDeferredStages (Valid stages bounded)
open HayateDeferredPadding (Sized shorter weight)
open HayateDeferredSum (target group)

def dimension (lift : Bool) := if lift then 18 else 11

def decode (lift : Bool) (gates : ℕ) (u : Source p) : Option (Entry r) :=
  if h : Valid u lift then
    if (stages u h).total ≤ 320*gates+96 then some ((stages u h).entry (dimension lift))
    else none
  else none

def readEntry (p : Plan r) (ctx : Digest) (lift : Bool) (gates : ℕ) (z : Page) :=
  (readSource p ctx lift z).bind (decode lift gates)

variable (p : Plan r) (ctx : Digest) (lift : Bool) (gates : ℕ) (z : Page)

def Issued (e : Entry r) :=
  ∃ u : Source p, readSource p ctx lift z = some u ∧
    ∃ h : Valid u lift, (stages u h).total ≤ 320*gates+96 ∧
      (stages u h).entry (dimension lift) = e

theorem decoded (e : Entry r) :
    readEntry p ctx lift gates z = some e ↔ Issued p ctx lift gates z e := by
  rw [readEntry,Option.bind_eq_some_iff]
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  unfold decode
  split
  · rename_i h
    by_cases size : (stages u h).total ≤ 320*gates+96 <;> simp [h,size]
  · rename_i h
    simp [h]

variable {p ctx lift gates z}

theorem limits {e : Entry r} (ok : readEntry p ctx lift gates z = some e) :
    e.1.terms ≤ 320*gates+96 ∧ e.1.queries < 2^64 ∧ e.1.width = 8 := by
  obtain ⟨u,_,h,cap,rfl⟩ := (decoded _ _ _ _ _ _).mp ok
  exact ⟨cap,(bounded u h).1,rfl⟩

theorem target_eq {e : Entry r} (ok : readEntry p ctx lift gates z = some e) (γ ρ : K) :
    ∃ u : Source p, readSource p ctx lift z = some u ∧
      ∃ h : Valid u lift, let v := stages u h
      (∀ s : Fin v.length, Sized v[s.val]) ∧
      e.2.target γ ρ = ∑ s : Fin v.length, group v[s.val] v.qmax γ ρ
        (WhirTableRows.offset v.heights s) := by
  obtain ⟨u,a,h,_,rfl⟩ := (decoded _ _ _ _ _ _).mp ok
  exact ⟨u,a,h,(bounded u h).2,target _ _ _ _⟩

theorem determined (x y : Entry r) (hx : Issued p ctx lift gates z x)
    (hy : Issued p ctx lift gates z y) : x = y :=
  Option.some.inj (((decoded _ _ _ _ _ _).mpr hx).symm.trans ((decoded _ _ _ _ _ _).mpr hy))

end
end FormalProof4FHE.HasteBoots.HayateDeferredParser
