module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesPrelude

@[expose] public section
/-! Assemble the outer product and child lookup messages at their draw offsets. -/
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

open HayateRustGkr (multiplicities)
variable {op : Opening l.r} {claim : Circuit.Statement k}
    {pair : Documents.Pair cfg claim} {hdr : Session cfg.version k}

/-- The outer product messages before and after one lookup. -/
structure ProductsAt (layout : Notice.Layout f) (body : task.P) (ls : List Buffer) : Prop where
  early : ∀ j < task.xs.length, ∀ s, ls[j]? = some s → layout.introSent body s.outer j
  late : ∀ j s, ls[task.xs.length+(HayateGkr.calls task.j task.n).length+j]? = some s →
    layout.finalSent body s.outer j

/-- One canonical vector on the parent and one child path for this role. -/
def LookupAt (layout : Notice.Layout f) (body : task.P) (book : Stream)
    (state : Buffer) (ts : List Token) :=
  ∃ data, atSlot book multiplicities layout.slot = some data ∧
    Before state ts multiplicities layout.slot data task.xs.length ∧
    ∀ x, TreeAt state ts (task.xs.length + 2*(task.j+1))
      layout.registry.2.width ((task.role body).registry x).data.path

theorem LookupAt.writes (msg : LookupAt layout body book state ts)
    (prod : ProductsAt layout body (state.samples ts)) :
    Writes layout body book (state.samples ts) := by
  obtain ⟨data,read,before,tree⟩ := msg
  refine ⟨prod.early,?_,?_,prod.late⟩
  · intro j _ s idx
    exact (before.at_sample (Nat.le_add_right _ _) idx).trans read.symm
  intro j lt s idx x
  simp only [HayateGkr.calls,List.length_append,List.length_replicate] at lt
  exact tree x j (by omega) s (by rwa [Nat.add_assoc])

structure OuterWrites (cfg : Suite l right) (h : Session cfg.version k)
    (op : Opening l.r) (ts us : List Token) (pair : Documents.Pair cfg claim) : Prop where
  main : Before (.top []) ts (name cfg.version k) 0
    ((HayateParentBytes.rotation cfg.version k cfg.small).encode h.x) 0
  key : Before (beginKey op ts) us (secondary cfg.version k) 0
    ((HayateParentBytes.key cfg.version k cfg.small).encode h.y) 0
  first : ProductsAt cfg.left.parser pair.front ((Buffer.top []).samples ts)
  second : ProductsAt cfg.right.parser pair.back ((beginKey op ts).samples us)

theorem OuterWrites.written (outer : OuterWrites cfg hdr op ts us pair)
    (one : LookupAt cfg.left.parser pair.front pair.page (.top []) ts)
    (two : LookupAt cfg.right.parser pair.back pair.page (beginKey op ts) us) :
    Written cfg hdr op ts us pair :=
  ⟨outer.main,outer.key,one.writes outer.first,two.writes outer.second⟩
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
