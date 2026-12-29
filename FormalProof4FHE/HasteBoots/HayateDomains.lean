module
public import FormalProof4FHE.HasteBoots.HayateByteReader
public import FormalProof4FHE.HasteBoots.HayateAncestry
import all Init.Data.String.Defs

@[expose] public section
/-!
# Separating native challenge and hash addresses

Classification uses the actual input bytes. It checks the first
frame tag and the last decoded request. Seed, finish, checkpoint,
empty type declaration and receipt calls use the digest side.
-/
namespace FormalProof4FHE.HasteBoots.HayateDomains

open InputIndexedOracle (Byte Input World)
open NativeRootMessage (Digest)
open NativeTranscript (utf8 Transcript new absorb appendBytes requestInput beginField)
open TranscriptFrame (Frame encode encodeMany Valid decodeAll lengthLimit)
open HayateChildren (effective)
open HayateAncestry (seedInput finishInput)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

def challenge (x : Input) : Prop :=
  x.head? = some 0 ∧ (((decodeAll x).getD []).getLast?.map effective = some true)

def framed (s : Transcript) :=
  s.input.head? = some 0 ∧ ∃ xs, decodeAll s.input = some xs

theorem snoc (xs : List Frame) (a : Frame) :
    encodeMany (xs ++ [a]) = encodeMany xs ++ encode a := by
  induction xs with
  | nil => simp [encodeMany]
  | cons x xs ih => simp only [List.cons_append,encodeMany,ih,List.append_assoc]

theorem starts (app : Input) (profile : Digest) (fits : app.length < lengthLimit) :
    framed (new app profile) := by
  let h : Frame := ⟨0,utf8 "protocol",utf8 "HasteBoots framed SHAKE256 v1"⟩
  let a : Frame := ⟨0,utf8 "application",app⟩
  let b : Frame := ⟨0,utf8 "trusted profile",List.ofFn profile⟩
  have vh : Valid h := by unfold Valid; decide +kernel
  have va : Valid a := ⟨by change (utf8 "application").length < lengthLimit; decide +kernel,fits⟩
  have vb : Valid b := ⟨by change (utf8 "trusted profile").length < lengthLimit; decide +kernel,
    by rw [List.length_ofFn]; decide⟩
  refine ⟨rfl,[h,a,b],(TranscriptFrame.decodeAll_eq_some_iff _ _).mpr ⟨?_,?_⟩⟩
  · simp [vh,va,vb]
  change (([] ++ encode h) ++ encode a) ++ encode b = _
  simp only [encodeMany,List.nil_append,List.append_nil,List.append_assoc]

variable {s : Transcript} (ok : framed s) {k : Fin 9} {name value : Input}
include ok

theorem added (fit : Valid ⟨k,name,value⟩) :
    let z := absorb s k name value
    framed z ∧ (challenge z.input ↔ effective ⟨k,name,value⟩ = true) := by
  obtain ⟨first,xs,hu⟩ := ok
  let t : Frame := ⟨k,name,value⟩
  let z := absorb s k name value
  have head : z.input.head? = some 0 := by
    change (s.input ++ encode t).head? = _
    rw [List.head?_append,first]
    rfl
  have dec : decodeAll z.input = some (xs ++ [t]) := by
    have d := TranscriptFrame.decodeAll_sound _ _ hu
    refine (TranscriptFrame.decodeAll_eq_some_iff _ _).mpr ⟨?_,?_⟩
    · intro u h
      rcases List.mem_append.mp h with h|h
      · exact d.1 _ h
      rw [List.mem_singleton.mp h]
      exact fit
    change s.input ++ encode t = _
    rw [snoc,d.2]
  refine ⟨⟨head,_,dec⟩,?_⟩
  change challenge z.input ↔ effective t = true
  simp [challenge,head,dec]

theorem append (n : name.length < lengthLimit) (v : value.length < lengthLimit) :
    framed (appendBytes s name value) :=
  (added (k := 1) (name := name) (value := value) ok ⟨n,v⟩).1

theorem bytes (n : name.length < lengthLimit) (count : ℕ) :
    challenge (requestInput s name count) ↔
      name ≠ HayateSeeds.label ∧ name ≠ utf8 "classical child finish" := by
  rw [NativeTranscript.requestInput,(added ok ⟨n,by rw [TranscriptFrame.littleEndian_length]; decide⟩).2]
  simp [effective]

theorem field (n : name.length < lengthLimit) (p count : ℕ) :
    challenge (beginField s name p count).run.1.pending.input ↔
      name ≠ utf8 "typed extension identity" := by
  let v := TranscriptFrame.littleEndian 16 p ++ TranscriptFrame.littleEndian 8 count
  have h : v.length < lengthLimit := by
    rw [List.length_append,TranscriptFrame.littleEndian_length,TranscriptFrame.littleEndian_length]
    decide
  change challenge (absorb s 4 name v).input ↔ _
  rw [(added ok ⟨n,h⟩).2]
  simp [effective]

theorem checkpoint :
    ¬ challenge (absorb s 8 (utf8 "parent checkpoint") []).input := by
  rw [(added ok (k := 8) (name := utf8 "parent checkpoint") (value := []) (by unfold Valid; decide +kernel)).2]
  decide +kernel

theorem seed (n : name.length < lengthLimit) (v : value.length < lengthLimit) :
    ¬ challenge (seedInput s name value) := by
  have h := (added (k := 6) (name := name) (value := value) ok ⟨n,v⟩).1
  rw [seedInput,bytes h (by decide +kernel)]
  exact fun a => a.1 rfl

theorem finish : ¬ challenge (finishInput s) := by
  rw [finishInput,bytes ok (by decide +kernel)]
  exact fun a => a.2 rfl

omit ok in
theorem receipt (x : Input) :
    ¬ challenge (utf8 "HasteBoots consumed field bytes v1" ++ x) := by
  simp [challenge,NativeTranscript.receipt_decode_rejected]

end
end FormalProof4FHE.HasteBoots.HayateDomains
