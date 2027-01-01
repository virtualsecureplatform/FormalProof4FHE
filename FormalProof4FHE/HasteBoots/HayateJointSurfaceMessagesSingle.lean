module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesNext

@[expose] public section
/-! Use only packet positions to prove product publication for both single-gate versions. -/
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
variable {data : Bytes} {state : Buffer} {index deadline : ℕ}

open HayateReadProducts (start afterMain)
variable {idx g : ℕ} {pre : Bool} {b₀ : Batch} {sample : Buffer}
    {pr : HayateZero.Proof (shape d) n}
/-- First draw after the two leading sections of the verifier. -/
def lateStart (task : Spec i k goal) := task.xs.length + (HayateGkr.calls task.j task.n).length

theorem PacketAt.during (sent : PacketAt state ts (idx+deadline) o pr)
    (hit : (state.samples ts)[idx+j]? = some sample) :
    Posted sample.outer o pr (j-deadline) := by
  simpa only [Nat.add_sub_add_left] using sent.posted hit

theorem PacketAt.folded {t : ℕ} {prod : HayateProducts.Proof r m n d t}
    (seen : ∀ i : Fin 6, PacketAt state ts (idx+1+i.val*(n+2)) (o.shift n i.val)
      (prod.proofs i))
    (hit : (state.samples ts)[j]? = some sample) :
    Notice.Layout.trials sample.outer o prod (j-idx) := by
  intro h _ _
  simpa only [Nat.sub_sub,Nat.add_assoc] using (seen h).posted hit

theorem ProductsAt.single16 {body : (Spec.single16 g).P}
    (early : PacketAt state ts 0 start body.product.proof)
    (late : PacketAt state ts (lateStart (Spec.single16 g)+18)
      (start.shift 17 1) body.gate.mono.messages) :
    ProductsAt (Notice.Layout.single16 g) body (state.samples ts) := by
  refine ⟨fun _ _ _ hit => early.posted hit,?_⟩
  intro j s hit
  exact late.during hit

theorem ProductsAt.single17 {body : (Spec.single17 g).P}
    (early : PacketAt state ts 0 start body.product.proof)
    (late : PacketAt state ts (lateStart (Spec.single17 g))
      (start.shift 17 1) body.gate.mono.messages) :
    ProductsAt (Notice.Layout.single17 g) body (state.samples ts) := by
  refine ⟨fun _ _ _ hit => early.posted hit,?_⟩
  intro j s hit
  exact late.during (deadline := 0) hit

theorem ProductsAt.singleKey {body : (Spec.singleSwitch g v).P}
    (early : PacketAt state ts 8 (afterMain pre 1 0) body.product.proof)
    (late : PacketAt state ts (lateStart (Spec.singleSwitch g v))
      ((afterMain pre 1 0).shift 7 1) body.extract.messages) :
    ProductsAt (Notice.Layout.singleKey g v pre) body (state.samples ts) := by
  refine ⟨fun _ _ _ hit => early.posted hit,?_⟩
  intro j s hit
  exact late.during (deadline := 0) hit
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
