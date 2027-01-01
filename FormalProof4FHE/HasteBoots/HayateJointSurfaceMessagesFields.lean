module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesPair

@[expose] public section
/-! Transfer all three circuit message formats by their exact label occurrences. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open InputIndexedOracle (World)
open Wire (Bytes)
open HayateRustTokens (Token Event)
open HayateFlow (Cursor)
open HayatePayload (Stream fields atSlot parent child)
open HayateRustFrames (CleanLabel values values_append values_field values_skip kept_bytes field_valid)
open HayateHistory (Page frames)
open NativeTranscript (Transcript utf8 absorb appendBytes challengeBytes requestInput forkChild)
open HayateParent (decoded)
open CircuitFlow (Visit Park snapshot unpark Seen)
open TranscriptFrame (Frame lengthLimit littleEndian)
open HayateCallList (effective)
open HayateConsistency (Log)
namespace Caller.Messages
variable {α : Type} {w : World} {x y u z : Cursor} {t : Token} {ts us : List Token}
    {xs ys : List Bytes} {log : CallLog α} {first second : ArgumentsAt α}
variable {a b key : Bytes} {s owner : Transcript} {j n : ℕ}
    {park : Park} {page : Page} {X : Type} {enc : X ↪ Bytes}
    {db : Log X} {here : List Bytes} {root extra : Stream}
open HayateMessageRead (Supplied)
open HayateGkrMessages (Sent SentLayer)
open HayatePackedMessages (Offset Posted)
open HayateHadamard (shape)
open HayateLocations (Version)
open NativePrefixCodec (Codec)
open Notice (Layout)
variable {v : Version} {A B : Type} {r d m jobs : ℕ} {fit : jobs < 2^64}
    {o : Offset} {tag : String} {codec : Codec A} {convert : A → B} {word : B}


theorem supplied_at (e : fields tag root = fields tag extra)
    (given : Supplied root tag j codec convert word) :
    Supplied extra tag j codec convert word := by
  obtain ⟨a,idx,out⟩ := given
  refine ⟨a,?_,out⟩
  rw [atSlot,←e]
  exact idx

theorem on_product {t : ℕ} {u : HayateZero.Proof (shape t) n}
    (e : ∀ tag, fields tag root = fields tag extra)
    (given : Posted root o u j) : Posted extra o u j :=
  ⟨fun h => supplied_at (e _) (given.1 h),
    fun i h => supplied_at (e _) (given.2 i h)⟩

theorem on_trials {u : HayateProducts.Proof r d n jobs m}
    (e : ∀ tag, fields tag root = fields tag extra)
    (given : Layout.trials root o u j) : Layout.trials extra o u j :=
  fun i lo hi => on_product e (given i lo hi)

theorem on_layer {p : HayateProductLayer.Proof jobs n}
    (e : ∀ tag, CleanLabel tag → fields tag root = fields tag extra)
    (given : SentLayer root fit p j) : SentLayer extra fit p j :=
  ⟨fun i h => supplied_at (e _ (by unfold CleanLabel; decide +kernel)) (given.1 i h),
    fun h => supplied_at (e _ (by unfold CleanLabel; decide +kernel)) (given.2 h)⟩

theorem on_tree {p : HayateProductTree.Path jobs n}
    (e : ∀ tag, CleanLabel tag → fields tag root = fields tag extra)
    (given : Sent root fit p j) : Sent extra fit p j := by
  induction p with
  | top =>
    rw [Sent] at given ⊢
    exact supplied_at (e _ (by unfold CleanLabel; decide +kernel)) given
  | step _ _ ih =>
    rw [Sent] at given ⊢
    exact ⟨ih given.1,on_layer e given.2⟩

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
