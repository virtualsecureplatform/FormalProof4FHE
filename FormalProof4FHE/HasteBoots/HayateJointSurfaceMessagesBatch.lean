module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesSingle

@[expose] public section
/-! Place all six trials, gate monomials and key extractions on the batch schedule. -/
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
theorem ProductsAt.many16 {body : (Spec.fused b₀ g).P}
    (early : ∀ i : Fin 6, PacketAt state ts (0+1+i.val*(17+2))
      (start.shift 17 i.val) (body.shared.proofs i))
    (late : ∀ j : Fin b₀.gates,
      PacketAt state ts (lateStart (Spec.fused b₀ g)+(j.val*37+18))
        ((start.shift 17 6).shift 17 j.val) (body.gates j).mono.messages) :
    ProductsAt (Notice.Layout.many16 b₀ g) body (state.samples ts) := by
  refine ⟨fun _ _ _ hit => PacketAt.folded (prod := body.shared) early hit,?_⟩
  intro j s hit h _ _
  rw [Nat.sub_sub]
  exact (late h).during hit

theorem ProductsAt.many17 {body : (Spec.prefixed b₀ g).P}
    (early : ∀ i : Fin 6, PacketAt state ts (0+1+i.val*(17+2))
      (start.shift 17 i.val) (body.shared.proofs i))
    (late : PacketAt state ts (lateStart (Spec.prefixed b₀ g))
      (start.shift 17 6) body.extra.mono.messages) :
    ProductsAt (Notice.Layout.many17 b₀ g) body (state.samples ts) := by
  refine ⟨fun _ _ _ hit => PacketAt.folded (prod := body.shared) early hit,?_⟩
  intro j s hit
  exact late.during (deadline := 0) hit

def digitDraws (k : ℕ) := (HayateCollect.calls (List.replicate 8 false) k).length

theorem ProductsAt.manyKey {body : (Spec.switching b₀ g v).P}
    (early : ∀ i : Fin 6, PacketAt state ts (digitDraws b₀.gates+1+i.val*(7+2))
      ((afterMain pre b₀.gates b₀.bits).shift 7 i.val) (body.shared.proofs i))
    (late : ∀ j : Fin b₀.gates, PacketAt state ts (lateStart (Spec.switching b₀ g v)+j.val*9)
      (((afterMain pre b₀.gates b₀.bits).shift 7 6).shift 7 j.val) (body.extracts j).messages) :
    ProductsAt (Notice.Layout.manyKey b₀ g v pre) body (state.samples ts) := by
  refine ⟨fun _ _ _ hit => PacketAt.folded (prod := body.shared) early hit,?_⟩
  intro j s hit h _ _
  exact (late h).during hit
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
