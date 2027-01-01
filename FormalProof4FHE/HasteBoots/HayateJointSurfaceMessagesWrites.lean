module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesLayouts

@[expose] public section
/-! Check session and circuit message positions directly on the operation lists. -/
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
open Notice.Layout (single16 single17 singleKey many16 many17 manyKey)
open ByteOracle.Xof.Deferred.Packed (Suite)
open HayateNative (Batch)
open Circuit.Replay (Spec)
variable {k : ℕ} {i : Fin 6} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {f : Notice.Fields task} {layout : Notice.Layout f}
    {l : Circuit.Replay.Rotation k} {right : Circuit.Replay.Key k} {cfg : Suite l right}
open Notice.Headers (Session)
open HayateParentBytes (name secondary)
open HayateDesign (Setup)
open HayateStatementWords (Key)
variable {small : k ≤ 1024} {side : Bool} {h : Session v k} {book : Stream}
    {main : Buffer} {ls : List Buffer} {body : task.P} {setup : Setup} {pk : Key}
    {raw : List HayateProfiles.Tape}


/-- Session bytes observed during a role. The first message stays at
index zero when the verifier switches roles. -/
def SessionAt (small : k ≤ 1024) (side : Bool) (h : Session v k) (root : Stream) :=
  atSlot root (name v k) 0 = some ((HayateParentBytes.rotation v k small).encode h.x) ∧
    (side = false → atSlot root (secondary v k) 0 =
      some ((HayateParentBytes.key v k small).encode h.y))

theorem SessionAt.visible (written : SessionAt small side h main.outer)
    (same : main.Matches page) : h.frame small side page := by
  unfold Notice.Headers.Session.frame
  simp only [atSlot,same.1]
  exact written

/-- Check the three sections at their scheduled offsets. Nothing about
the oracle, the challenge replies or their addresses is needed here. -/
structure Writes (layout : Notice.Layout f) (body : task.P) (book : Stream)
    (ls : List Buffer) : Prop where
  early : ∀ j < task.xs.length, ∀ s, ls[j]? = some s → layout.introSent body s.outer j
  counts : ∀ j < (HayateGkr.calls task.j task.n).length, ∀ s,
    ls[task.xs.length+j]? = some s →
    atSlot s.outer "canonical mult-gkr multiplicities v1" layout.slot =
      atSlot book "canonical mult-gkr multiplicities v1" layout.slot
  tree : ∀ j, 2*(task.j+1)+j < (HayateGkr.calls task.j task.n).length → ∀ s,
    ls[task.xs.length+(2*(task.j+1)+j)]? = some s → ∀ x,
      Sent s.inner layout.registry.2.width ((task.role body).registry x).data.path j
  late : ∀ j s, ls[task.xs.length+(HayateGkr.calls task.j task.n).length+j]? = some s →
    layout.finalSent body s.outer j

theorem Writes.visible (written : Writes layout body book ls) (use : ReadsFields layout)
    (atIndex : ls[j]? = some main) (same : main.Matches page) :
    layout.transmitted setup body raw book page j := by
  have e : ∀ tag, fields tag main.outer = fields tag (parent page) :=
    fun tag => (same.1 tag).symm
  unfold Notice.Layout.transmitted
  dsimp only
  split
  · rename_i h
    exact use.early e (written.early _ h _ atIndex)
  rename_i h
  split
  · rename_i lo
    have pos := Nat.add_sub_of_le (le_of_not_gt h)
    constructor
    · have got := written.counts _ lo main (by rw [pos]; exact atIndex)
      unfold Notice.Layout.counts
      rw [atSlot,same.1]
      exact got
    intro ready
    apply on_tree (root := main.inner) (fun tag clean => (same.2 tag clean).symm)
    apply written.tree
    · rwa [Nat.add_sub_of_le ready]
    rw [Nat.add_sub_of_le ready,pos]
    exact atIndex
  rename_i later
  apply use.late e
  apply written.late
  convert atIndex using 2
  omega

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
