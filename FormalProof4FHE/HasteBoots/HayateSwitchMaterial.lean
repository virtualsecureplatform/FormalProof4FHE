module
public import FormalProof4FHE.HasteBoots.HayateSwitchIndependent
public import FormalProof4FHE.HasteBoots.WhirProofBytes

@[expose] public section
/-! The public material file is an unframed array of canonical
little-endian weights. Its reader accepts exactly the prescribed bytes
for every setup. The proof reader separately allows every raw WhirProofBytes.word. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Parameters
open NativeFields (Goldilocks)
open TranscriptFrame (littleEndian_length)
open NativePrefixCodec (Codec readCount readCount_encode)
open WhirMultiProof (baseValue)


theorem raw_prefix {x tail : Bytes} {u : Raw} (eq : WhirProofBytes.word.read x = some (u,tail)) :
    x = raw u ++ tail := by
  change (NativeIndexInputView.readU64 (x.take 8)).map (fun w => (w,x.drop 8)) = _ at eq
  obtain ⟨w,hw,eq⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact (List.take_append_drop 8 x).symm.trans
    (congrArg (· ++ x.drop 8) (NativeIndexInputView.readU64_sound _ _ hw))

theorem canonical (u : Raw) (h : u.val < NativeFields.goldilocksModulus) :
    gold (baseValue u) = u := by
  apply Fin.ext
  exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt h)

def checked : NativePrefixCodec.Codec Goldilocks where
  encode := limb
  read x := (WhirProofBytes.word.read x).bind fun (v,t) =>
    if v.val < NativeFields.goldilocksModulus then some (baseValue v,t) else none
  read_encode v t := by
    change (WhirProofBytes.word.read (WhirProofBytes.word.encode (gold v) ++ t)).bind _ = _
    rw [WhirProofBytes.word.read_encode,Option.bind_some]
    simp only [gold_eq,ite_eq_left (show (gold v).val < NativeFields.goldilocksModulus from ZMod.val_lt v)]

theorem checked_prefix {x tail : Bytes} {v : Goldilocks} (eq : checked.read x = some (v,tail)) :
    x = limb v ++ tail := by
  rw [checked] at eq
  obtain ⟨⟨u,t⟩,h,h'⟩ := Option.bind_eq_some_iff.mp eq
  dsimp only at h'
  split at h'
  · rename_i small
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h')
    rw [limb,canonical u small]
    exact raw_prefix h
  contradiction

theorem list_prefix {x tail : Bytes} {xs : List Goldilocks}
    (eq : readCount checked n x = some (xs,tail)) :
    xs.length = n ∧ x = xs.flatMap limb ++ tail := by
  induction n generalizing x xs with
  | zero =>
    simp only [readCount,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [readCount] at eq
    obtain ⟨⟨v,t⟩,hv,h⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨⟨us,z⟩,hu,e⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨len,hx⟩ := ih hu
    dsimp only at hx
    simp only [List.length_cons,len,checked_prefix hv,hx,List.flatMap_cons,List.append_assoc,and_self]

def readWeights (n : ℕ) (x : Bytes) : Option (Fin n → Goldilocks) := do
  let (xs,t) ← readCount checked n x
  if h : xs.length = n ∧ t = [] then
    some (fun i => xs[i.val]'(by rw [h.1]; exact i.isLt))
  else none

theorem weights_iff (x : Bytes) (v : Fin n → Goldilocks) :
    readWeights n x = some v ↔ x = array limb v := by
  constructor
  · intro h
    rw [readWeights] at h
    obtain ⟨⟨xs,t⟩,read,eq⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at eq
    split at eq
    · rename_i key
      obtain ⟨rfl,rfl⟩ := key
      obtain rfl := Option.some.inj eq
      have hx := (list_prefix read).2
      rw [List.append_nil] at hx
      change x = (List.ofFn xs.get).flatMap limb
      rwa [List.ofFn_get]
    contradiction
  rintro rfl
  have ok := readCount_encode checked (List.ofFn v) []
  rw [List.length_ofFn,List.append_nil] at ok
  change readCount checked n (array limb v) = _ at ok
  simp only [readWeights,ok,Option.bind_eq_bind,Option.bind_some,List.length_ofFn,and_self,dite_true,List.getElem_ofFn]

def file (a : Setup) := array limb (assemble.symm a)
def load (x : Bytes) := (readWeights total x).map assemble

theorem file_size (a : Setup) : (file a).length = 67960832 := by
  rw [file,array_len _ limb_len,total_eq]

theorem map_eq {A B : Type} (e : A ≃ B) (x : Option A) (b : B) :
    x.map e = some b ↔ x = some (e.symm b) := by
  cases x <;> simp
  constructor <;> rintro rfl <;> simp

theorem load_iff (x : Bytes) (a : Setup) : load x = some a ↔ x = file a := by
  rw [load,map_eq,weights_iff,file]

theorem delivered (w : InputIndexedOracle.World) : load (file (generate w)) = some (generate w) :=
  (load_iff _ _).mpr rfl

end Parameters

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
