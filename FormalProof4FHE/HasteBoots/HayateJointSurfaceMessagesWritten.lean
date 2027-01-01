module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesBefore

@[expose] public section
/-! Check the two headers once and derive publication from the actual operation lists. -/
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
variable {role : Spec (Vectors.index side) k goal} {rdr : Notice.RoleReader v side role}
    {d₀ : role.P} {op : Opening l.r} {claim : Circuit.Statement k}
    {pair : Documents.Pair cfg claim} {hdr : Session cfg.version k}


theorem publication (seen : CapturedAt w x ts ls) (read : ReadsFields rdr.parser)
    (header : ∀ (j : ℕ) (s : Buffer), ls[j]? = some s → SessionAt small side h s.outer)
    (writes : Writes rdr.parser d₀ book ls) :
    Draws.posts small rdr h setup w x ts xs d₀ book := by
  intro j _ key park _ atDraw
  obtain ⟨s,idx,got⟩ := seen j key park atDraw
  exact ⟨(header j s idx).visible got,writes.visible read idx got⟩

/-- An obligation on just the two lists of primitive operations, the
session bytes, the opening claim and the decoded proof. -/
structure Written (cfg : Suite l right) (h : Session cfg.version k)
    (op : Opening l.r) (ts us : List Token) (pair : Documents.Pair cfg claim) : Prop where
  main : Before (.top []) ts (name cfg.version k) 0
    ((HayateParentBytes.rotation cfg.version k cfg.small).encode h.x) 0
  key : Before (beginKey op ts) us (secondary cfg.version k) 0
    ((HayateParentBytes.key cfg.version k cfg.small).encode h.y) 0
  first : Writes cfg.left.parser pair.front pair.page ((Buffer.top []).samples ts)
  second : Writes cfg.right.parser pair.back pair.page ((beginKey op ts).samples us)

theorem Written.posts (sent : Written cfg hdr op ts us pair) (read : ByFields cfg)
    (seen : CapturedAt w x ts ((Buffer.top []).samples ts))
    (next : CapturedAt w y us ((beginKey op ts).samples us)) :
    Draws.posts cfg.small cfg.left hdr setup w x ts xs pair.front pair.page ∧
    Draws.posts cfg.small cfg.right hdr setup w y us ys pair.back pair.page := by
  refine ⟨publication seen read.1 ?_ sent.first,publication next read.2 ?_ sent.second⟩
  · intro j s idx
    exact ⟨sent.main.at_sample (Nat.zero_le _) idx,fun h => by contradiction⟩
  intro j s idx
  have prior : ((Buffer.top []).final ts).outer <+: (beginKey op ts).outer :=
    List.prefix_append _ _
  exact ⟨retained (prior.trans (Buffer.sample_le idx)) sent.main.last,
    fun _ => sent.key.at_sample (Nat.zero_le _) idx⟩

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
