module
public import FormalProof4FHE.HasteBoots.HayatePackedMessages

@[expose] public section
/-!
# Reading product messages from the parent

The caller provides the public source maps. The only packed
polynomials used by the reader come from the parent transcript.
Offsets count first messages and round messages separately.
-/
namespace FormalProof4FHE.HasteBoots.HayateReadProducts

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
open HayatePackedMessages (Offset Posted parse active selected trials parsed repeated)
open HayateDelivered (each)
open HayateHadamard (Data Factor)
open HayateMatrix (Source)
open HayateNative (Batch Product Prefix FusedGate accTrack)
open HayateEquality (Track)
open HayateSingle (Plain)

variable {r d n t k g e : ℕ}

def start : Offset := ⟨0,0⟩

def afterMain (pre : Bool) (gates bits : ℕ) : Offset :=
  let count := if gates = 1 then 1 else 6
  let o := start.shift 17 count
  if pre then o.shift (17+bits) 1 else o.shift 17 gates

abbrev Tables (r d n : ℕ) := Factor 1 → Source r d (n+1)
abbrev Maps (r : ℕ) := (∀ i, Source r 18 (accTrack i).vars) × Tables r 18 17
abbrev Final (r k e : ℕ) := Tables r 18 (17+e) × (Fin k → Source r 18 (Track.full 8).vars)

variable (xs : Stream) (o : Offset)

def one (a : Data r d n t 0) (i : ℕ) := both Prod.mk (some a) (parse xs o n i)

def common (a : Data r d n t g) (i : ℕ) := both Prod.mk (some a) (trials xs o n i)

def readProduct (a : Tables r d n) (i : ℕ) := both Prod.mk (some a) (parse xs o n i)

def readGate (a : Maps r) (i : ℕ) := both Prod.mk (some a.1) (readProduct xs o a.2 (i-18))

def readPrefix (a : Final r k e) (i : ℕ) :=
  both Prod.mk (readProduct xs o a.1 i) (some a.2)

def readGates (a : Fin k → Maps r) (i : ℕ) :=
  active 37 (fun j => readGate xs (o.shift 17 j.val) (a j)) i

def readKeys (a : Fin k → Tables r 11 7) (i : ℕ) :=
  active 9 (fun j => readProduct xs (o.shift 7 j.val) (a j)) i

theorem plain (a : Data r d n t 0) (u : Plain r d n t) (i : ℕ) :
    one xs o a i = some (HayateDelivered.plain u i) ↔
      a = u.data ∧ Posted xs o u.proof i := by
  erw [one,HayateDelivered.plain,pair_eq,Option.some.injEq,parsed]

theorem shared (a : Data r d n t g) (u : HayateProducts.Proof r d n t g) (i : ℕ) :
    common xs o a i = some (HayateDelivered.shared u i) ↔
      a = u.data ∧ ∀ j : Fin 6, j.val*(n+2) ≤ i-1 → i-1 < (j.val+1)*(n+2) →
        Posted xs (o.shift n j.val) (u.proofs j) (i-1-j.val*(n+2)) := by
  erw [common,HayateDelivered.shared,pair_eq,Option.some.injEq,repeated]

theorem product (a : Tables r d n) (u : Product r d n) (i : ℕ) :
    readProduct xs o a i = some (HayateDelivered.product u i) ↔
      a = u.tables ∧ Posted xs o u.messages i := by
  erw [readProduct,HayateDelivered.product,pair_eq,Option.some.injEq,parsed]

theorem gate (a : Maps r) (u : FusedGate r) (i : ℕ) :
    readGate xs o a i = some (HayateDelivered.gate u i) ↔
      a.1 = u.residual ∧ a.2 = u.mono.tables ∧ Posted xs o u.mono.messages (i-18) := by
  erw [readGate,HayateDelivered.gate,pair_eq,Option.some.injEq,product]

theorem sums (a : Final r k e) (u : Prefix r k e) (i : ℕ) :
    readPrefix xs o a i = some (HayateDelivered.sums u i) ↔
      (a.1 = u.mono.tables ∧ Posted xs o u.mono.messages i) ∧ a.2 = u.finalSum := by
  erw [readPrefix,HayateDelivered.sums,pair_eq,product,Option.some.injEq]

theorem fused (a : Fin k → Maps r) (u : Fin k → FusedGate r) (i : ℕ) :
    readGates xs o a i = some (each 37 (fun j => HayateDelivered.gate (u j)) i) ↔
      ∀ j : Fin k, j.val*37 ≤ i → i < (j.val+1)*37 →
        (a j).1 = (u j).residual ∧ (a j).2 = (u j).mono.tables ∧
        Posted xs (o.shift 17 j.val) (u j).mono.messages (i-j.val*37-18) := by
  erw [readGates,selected]
  refine forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact gate xs _ _ _ _

theorem keys (a : Fin k → Tables r 11 7) (u : Fin k → Product r 11 7) (i : ℕ) :
    readKeys xs o a i = some (each 9 (fun j => HayateDelivered.product (u j)) i) ↔
      ∀ j : Fin k, j.val*9 ≤ i → i < (j.val+1)*9 →
        a j = (u j).tables ∧ Posted xs (o.shift 7 j.val) (u j).messages (i-j.val*9) := by
  erw [readKeys,selected]
  refine forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact product xs _ _ _ _

end
end FormalProof4FHE.HasteBoots.HayateReadProducts
