module
public import FormalProof4FHE.HasteBoots.HayateFollow
public import FormalProof4FHE.HasteBoots.HayateFramed
public import FormalProof4FHE.HasteBoots.NativeChildSeedView

@[expose] public section
/-!
# Navigating the native transcript by recorded digest queries

A child contains the seed response in a fixed header frame. Its
preimage is the request on the parent. Conversely a finish frame
on the parent names the final request on a child. The proof works
also for paths that alternate these operations.
-/
namespace FormalProof4FHE.HasteBoots.HayateAncestry

open InputIndexedOracle (Input World block)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript utf8 absorb requestInput forkChild beginField)
open NativeChildSeedView (quote HasHeader)
open TranscriptFrame (Frame decodeAll lengthLimit)
open HayateFollow (Decoder)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 17000

abbrev Link := Input → Option Digest

def follow (tag : Link) (x : Input) : Decoder Input 1 :=
  (Decoder.fromOption (tag x)).bind Decoder.ask

variable {old : Cache} (free : ¬ Collision old) {x y : Input} {d : Digest}

theorem next (tag : Link) (read : tag x = some d) (found : old y = some d)
    (safe : ¬ Collision old) : (follow tag x).read old = some y :=
  Decoder.run (x := Decoder.fromOption (tag x)) (f := Decoder.ask) read
    (Decoder.issued safe found)

def walk : (tags : List Link) → Input → Decoder Input tags.length
  | [], z => Decoder.pure z
  | tag :: tags,z => ((follow tag z).bind (walk tags)).widen (by simp [Nat.add_comm])

inductive Route (old : Cache) : List Link → Input → Input → Prop where
  | done (x : Input) : Route old [] x x
  | step {tags : List Link} {tag : Link} {x y z : Input} {d : Digest}
      (read : tag x = some d) (entry : old y = some d) (more : Route old tags y z) :
      Route old (tag::tags) x z

include free in
theorem traverse {tags : List Link} (r : Route old tags x y) :
    (walk tags x).read old = some y := by
  induction r with
  | done => rfl
  | @step tags tag x y z d read entry rest ih =>
    rw [walk]
    exact Decoder.run (x := follow tag x) (f := walk tags) (next tag read entry free) ih

def seedInput (p : Transcript) (name context : Input) :=
  requestInput (absorb p 6 name context) (utf8 "classical child seed") 64

def finishInput (c : Transcript) :=
  requestInput c (utf8 "classical child finish") 64

def finish (j : ℕ) (label : Input) : Link := fun z => do
  let frames ← decodeAll z
  let w ← frames[j]?
  if w.kind = 7 ∧ w.label = label then NativeExactCodec.read NativeByteCodec.digest w.message
  else none

theorem restored (xs ys : List Frame) (label : Input)
    (ok : decodeAll x = some (xs ++ ⟨7,label,List.ofFn d⟩ :: ys)) :
    finish xs.length label x = some d := by
  simp only [finish,ok,Option.bind_some,Option.bind_eq_bind,
    List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,and_self,ite_true]
  simpa only [NativeByteCodec.digest_encode] using NativeExactCodec.read_encode NativeByteCodec.digest d

include free

theorem child (xs ys : List Frame) (label : Input) (c : Transcript)
    (ok : decodeAll x = some (xs ++ ⟨7,label,List.ofFn d⟩ :: ys))
    (logged : old (finishInput c) = some d) :
    (follow (finish xs.length label) x).read old = some (finishInput c) :=
  next _ (restored _ _ _ ok) logged free

theorem parent (p : Transcript) (name context : Input) (h : HayateFramed.child x d)
    (logged : old (seedInput p name context) = some d) :
    (follow quote x).read old = some (seedInput p name context) :=
  next _ (HayateFramed.header h) logged free

theorem fork (world : World) (p : Transcript) (name context : Input)
    (labelFits : name.length < lengthLimit) (contextFits : context.length < lengthLimit)
    (logged : old (seedInput p name context) =
      some (block world (seedInput p name context) 0 64)) :
    (follow quote (forkChild world p name context).run.1.2.input).read old =
      some (seedInput p name context) :=
  next _ (NativeChildSeedView.quote_forkChild world p name context labelFits contextFits)
    logged free

variable {c : Transcript} {profile : Digest} {label ctx : Input}
    (h : HasHeader c profile label ctx d)
include h

theorem bytes (field : Input) (count : ℕ) (size : field.length < lengthLimit)
    (logged : old y = some d) :
    (follow quote (requestInput c field count)).read old = some y :=
  next _ (h.request field count size) logged free

theorem scalars (field : Input) (modulus count : ℕ) (size : field.length < lengthLimit)
    (logged : old y = some d) :
    (follow quote (beginField c field modulus count).run.1.pending.input).read old = some y :=
  next _ (h.beginField field modulus count size) logged free

end
end FormalProof4FHE.HasteBoots.HayateAncestry
