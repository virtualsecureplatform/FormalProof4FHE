module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesFields

@[expose] public section
/-! Every projected layout uses the same label-based interpretation of the transcript. -/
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


/-- Prefix and terminal checks inspect only the ordered application
fields. This must be shown for each concrete parser. -/
structure ReadsFields (layout : Notice.Layout f) : Prop where
  early : ∀ {root extra}, (∀ tag, fields tag root = fields tag extra) →
    ∀ {body j}, layout.introSent body root j → layout.introSent body extra j
  late : ∀ {root extra}, (∀ tag, fields tag root = fields tag extra) →
    ∀ {body j}, layout.finalSent body root j → layout.finalSent body extra j

theorem single_fused (g : ℕ) : ReadsFields (single16 g) :=
  ⟨fun e => on_product e,fun e => on_product e⟩

theorem single_prefix (g : ℕ) : ReadsFields (single17 g) :=
  ⟨fun e => on_product e,fun e => on_product e⟩

theorem single_switch (g : ℕ) (v : Version) (pre : Bool) : ReadsFields (singleKey g v pre) :=
  ⟨fun e => on_product e,fun e => on_product e⟩

theorem batch_fused (b : Batch) (g : ℕ) : ReadsFields (many16 b g) :=
  ⟨fun e => on_trials e,
    fun {_ _} e {_ _} given idx lo hi => on_product e (given idx lo hi)⟩

theorem batch_prefix (b : Batch) (g : ℕ) : ReadsFields (many17 b g) :=
  ⟨fun e => on_trials e,fun e => on_product e⟩

theorem batch_switch (b : Batch) (g : ℕ) (v : Version) (pre : Bool) :
    ReadsFields (manyKey b g v pre) :=
  ⟨fun e => on_trials e,
    fun {_ _} e {_ _} given idx lo hi => on_product e (given idx lo hi)⟩

def ByFields (cfg : Suite l right) := ReadsFields cfg.left.parser ∧ ReadsFields cfg.right.parser

theorem direct16 (g h : ℕ) : ByFields (Suite.one16 g h) :=
  ⟨single_fused _,single_switch _ _ _⟩

theorem direct17 (g h : ℕ) : ByFields (Suite.one17 g h) :=
  ⟨single_prefix _,single_switch _ _ _⟩

theorem folded16 (b : Batch) (g h : ℕ) : ByFields (Suite.protocol16 b g h) :=
  ⟨batch_fused _ _,batch_switch _ _ _ _⟩

theorem folded17 (b : Batch) (g h : ℕ) : ByFields (Suite.protocol17 b g h) :=
  ⟨batch_prefix _ _,batch_switch _ _ _ _⟩

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
