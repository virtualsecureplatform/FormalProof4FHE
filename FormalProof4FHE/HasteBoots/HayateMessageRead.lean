module
public import FormalProof4FHE.HasteBoots.HayatePayload

@[expose] public section
/-!
# Recovering the messages already visible to a verifier

A message due at the current challenge must parse completely.
An absent future message has no effect on the result.
-/
namespace FormalProof4FHE.HasteBoots.HayateMessageRead

open InputIndexedOracle (Input Byte)
open NativeTranscript (utf8)
open TranscriptFrame (Frame decodeAll)
open NativePrefixCodec (Codec usize fixed product readCount)
open NativeUsizeMessage (Usize)
open NativeExactCodec (read)
open WhirMultiProof (Raw raw array baseValue)
open WhirProofBytes (word)
open HayateLeaves (Sextic decode)
open HayateGoldSix (K basis)
open HayateProfiles (Tape)
open HayateHistory (Page)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


open HayateMessageBytes (tuple extension)
open HayatePayload (Stream child parent fields atSlot get found collect collected prefixed ordinal)

variable {A B C : Type} {n : ℕ}

def Supplied (xs : Stream) (name : String) (i : ℕ) (c : Codec A) (convert : A → B) (b : B) :=
  ∃ a, atSlot xs name i = some (c.encode a) ∧ convert a = b

theorem supplied (xs : Stream) (name : String) (i : ℕ) (c : Codec A) (convert : A → B)
    (b : B) :
    get xs name i c convert = some b ↔ Supplied xs name i c convert b :=
  found xs name i c convert b

def both (f : A → B → C) (x : Option A) (y : Option B) : Option C :=
  x.bind fun a => y.map (f a)

theorem both_eq (f : A → B → C) (inj : ∀ a b c d, f a b = f c d → a = c ∧ b = d)
    (x : Option A) (y : Option B) (a : A) (b : B) :
    both f x y = some (f a b) ↔ x = some a ∧ y = some b := by
  cases x with
  | none => simp [both]
  | some x =>
    cases y with
    | none => simp [both]
    | some y =>
      simp only [both,Option.bind_some,Option.map_some,Option.some.injEq]
      exact ⟨inj x y a b,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem pair_eq (x : Option A) (y : Option B) (a : A) (b : B) :
    both Prod.mk x y = some (a,b) ↔ x = some a ∧ y = some b :=
  both_eq Prod.mk (fun _ _ _ _ => Prod.mk.inj) x y a b

def whenReady (k i : ℕ) (read : Option A) : Option (Option A) :=
  if k ≤ i then read.map some else some none

theorem ready (k i : ℕ) (x : Option A) (a : A) :
    whenReady k i x = some (HayateWhirMessages.atTime k a i) ↔
      (k ≤ i → x = some a) := by
  by_cases ok : k ≤ i <;> simp [whenReady,HayateWhirMessages.atTime,ok]

def mask [Zero A] (test : Prop) [Decidable test] (x : Option A) :=
  if test then x else some 0

theorem masked [Zero A] (test : Prop) [Decidable test] (x : Option A) (a : A) :
    mask test x = some (if test then a else 0) ↔ (test → x = some a) := by
  by_cases ok : test <;> simp [mask,ok]

theorem slots [Zero A] (test : Fin n → Prop) [DecidablePred test]
    (x : Fin n → Option A) (a : Fin n → A) :
    collect (fun j => mask (test j) (x j)) =
        some (fun j => if test j then a j else 0) ↔
      ∀ j, test j → x j = some (a j) := by
  rw [collected]
  simp only [masked]

end
end FormalProof4FHE.HasteBoots.HayateMessageRead
