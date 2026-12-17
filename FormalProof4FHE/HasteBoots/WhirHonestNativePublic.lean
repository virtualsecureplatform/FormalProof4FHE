module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeFrame
import all Init.Data.String.Defs

@[expose] public section
/-! Construct the public PBS plan and its bound statement at the Goldilocks binary dimensions. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePublic
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open NativeGoldPbsSetupWire (Setup)
open NativePrefixCodec (Vector)
open WhirHonestDecoderWire (Header Sources front marker)
open WhirHonestDecoderPrefix (Descriptor preamble suite schedule)
open WhirHonestDecoderClaim (Parameters Triple claim word)
open WhirHonestDecoderPublic (Plan TripleFor)
open WhirHonestCompleteBinding (Envelope Space frames)
open WhirHonestCompleteInputs (triple design)
open WhirHonestNativeGates (reserve publicDigits place space)
open WhirPbsRows (Ciphertext)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open TranscriptFrame (Valid Frame lengthLimit)
noncomputable section

structure Trusted where
  key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13
  br : Fin 16 → Digest
  ks : Fin 13 → Digest
  left : Digest
  right : Digest
  contexts : Fin 17 → Digest
  descriptor : Descriptor
  size : descriptor.rest.length < 2^32

structure Binding where
  coefficients : Fin 17 → Digest
  inputs : Fin 2 → Digest
  accumulators : Fin 4 → Digest
  finalRow : Fin 2048 → NativeFields.Goldilocks

def vec {A : Type} {n : ℕ} (f : Fin n → A) (h : n < 2^64) : Vector A :=
  ⟨List.ofFn f,by simpa only [List.length_ofFn] using h⟩

theorem size {A : Type} {n : ℕ} (f : Fin n → A) (h : n < 2^64) :
    (vec f h).val.length = n := List.length_ofFn

variable (t : Trusted) (c : Case)

def setup : Setup :=
  ⟨⟨1024,728,8,5,1,1⟩,⟨vec t.br (by decide),t.left,1024,728,8⟩,
    ⟨⟨1024,728,5,1⟩,t.right,vec t.ks (by decide)⟩⟩

def header : Header :=
  ⟨preamble c.d t.descriptor,setup t,vec t.contexts (by decide),size ..,8⟩

def parameters : Parameters := ⟨header t c,⟨show (1024 : ℕ) ≠ 0 by decide⟩,show 728 ≤ (1024 : ℕ) by decide,8,13,t.key⟩

variable (x y : Ciphertext 728) (a : Memory) (b : Binding)

def sources : Sources := (vec b.coefficients (by decide),vec b.inputs (by decide),
  vec b.accumulators (by decide),vec (word ∘ b.finalRow) (by decide))

def plan : Plan :=
  ⟨parameters t c,c,t.descriptor,rfl,fun _ =>
    WhirPbsHonest.honest (claim (parameters t c) (x,y,x)) a (publicDigits c.m 1024)⟩

local notation "P" => plan t c x y a
abbrev verifier := design P x y a (place P x y)
abbrev message := triple P x y

theorem room (h : reserve c) : Space (verifier t c x y a) (message t c x y a) :=
  space P x y a rfl rfl h

theorem prefixValid (f : Frame) (hf : f ∈ front (header t c)) : Valid f := by
  change f ∈ preamble c.d t.descriptor ++ [marker] at hf
  simp only [preamble,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with ((h|h)|h)|h
  · rcases h with rfl|rfl|rfl|rfl
    · unfold Valid; decide
    · unfold Valid; decide
    · unfold Valid
      simp only [List.length_ofFn]
      decide
    · unfold Valid; decide
  · have mem := List.mem_of_mem_take h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> unfold Valid <;> decide
  · rcases h with rfl|rfl
    · refine ⟨by dsimp only; decide,?_⟩
      change t.descriptor.rest.length + 1 < 256^8
      have := t.size
      omega
    · refine ⟨by dsimp only; decide,?_⟩
      change (suite t.descriptor.hash).length < lengthLimit
      cases t.descriptor.hash <;> decide
  · subst f
    unfold Valid
    decide

def envelope : Envelope (verifier t c x y a) (message t c x y a) where
  src := sources b
  count := ⟨size b.coefficients (by decide),size b.inputs (by decide),
    size b.accumulators (by decide),size (word ∘ b.finalRow) (by decide)⟩
  fits := by
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact prefixValid t c f h
    · rw [List.mem_singleton.mp h]
      exact WhirHonestNativeFrame.valid (header t c) (size t.br (by decide)) (size t.ks (by decide)) rfl
        (message t c x y a) (sources b)
        (size b.coefficients (by decide)) (size b.inputs (by decide))
        (size b.accumulators (by decide)) (size (word ∘ b.finalRow) (by decide))

end
end FormalProof4FHE.HasteBoots.WhirHonestNativePublic
