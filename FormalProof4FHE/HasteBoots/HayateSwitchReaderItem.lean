module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderPair
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeReaderList

@[expose] public section
/-! Services at the five specializations of Vec::read. Each
specialization has its own extracted body. The child reader supplies
the value to push and the actual suffix of the remaining input. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Reader
open InputIndexedOracle (Byte)
open InputIndexedOracle renaming Input → Octets
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord)
open TranscriptFrame (fromLittleEndian)
open Wire (Sextic)
open Wire.Replay
open Source.Code (Entry Path Total)

open NativePrefixCodec (Codec Vector)

structure Item (X : Type) where
  put : Put X
  get : Read X
  run : Run X

structure Agrees (item : Item X) (c : Codec X) : Prop where
  inverse : ∀ x, item.get (item.put x) = some x
  correct : ∀ bs, item.run bs = some (c.read bs)

def putDigest (d : Digest) : V := .pair (blob (List.ofFn d)) .empty

def hashItem : Item Digest := ⟨putDigest,readDigest,digest⟩
def wordItem : Item GoldWord := ⟨limb,readWord,word⟩
def fieldItem : Item Sextic := ⟨scalar,readScalar,field⟩
def pairItem : Item Pair := ⟨putPair,readPair,pair⟩

theorem hash_agrees : Agrees hashItem NativeByteCodec.digest := by
  refine ⟨?_,digest_eq⟩
  intro x
  change readDigest (putDigest x) = some x
  have len : (List.ofFn x).length = 64 := List.length_ofFn
  change (if h : (List.ofFn x).length = 64 then
    some (fun i : Fin 64 => (List.ofFn x)[i.val]'(by rw [h]; exact i.isLt)) else none) = _
  rw [dite_eq_left len]
  congr 1
  funext i
  rw [List.getElem_ofFn]

theorem word_agrees : Agrees wordItem WhirProofBytes.word := ⟨read_limb,word_eq⟩
theorem field_agrees : Agrees fieldItem Rust.scalar := ⟨read_scalar,field_eq⟩
theorem pair_agrees : Agrees pairItem (NativePrefixCodec.product Rust.scalar Rust.scalar) :=
  ⟨read_pair,pair_eq⟩

inductive Kind
  | digests | rounds | fields | pairs | words

def Kind.body : Kind → Body
  | .digests => Code.readerDigests
  | .rounds => Code.readerRounds
  | .fields => Code.readerFields
  | .pairs => Code.readerPairs
  | .words => Code.readerWords

def listCall (child : Item X) (id : ℕ) (xs : List V) (m : M) : Reply Data Unit :=
  match id,xs with
  | 11,[] | 18,[] | 24,[] | 72,[] | 77,[] => some (.vector 0 (fun _ => .empty),m)
  | 12,[_] | 19,[_] | 25,[_] | 73,[_] | 78,[_] => some (.absent,m)
  | 15,[.custom (.bytes bs)] | 20,[.custom (.bytes bs)] | 26,[.custom (.bytes bs)]
  | 74,[.custom (.bytes bs)] | 65,[.custom (.bytes bs)] =>
    (runOn child.run child.put bs).map (·,m)
  | 16,[x] | 21,[x] | 27,[x] | 75,[x] | 66,[x] => (branch x).map (·,m)
  | 17,[.ptr p,x] | 22,[.ptr p,x] | 28,[.ptr p,x] | 76,[.ptr p,x] | 79,[.ptr p,x] =>
    Source.push m p x
  | _,_ => common id xs m

def listVM (child : Item X) : VM := ⟨Code.sexticGlobal,listCall child⟩

def vector (k : Kind) (child : Item X) : Item (Vector X) :=
  ⟨putVec child.put,readVec child.get,
    execute (listVM child) k.body (8*2^64+9) (readVec child.get)⟩

theorem grow (put : Put X) (xs : List X) (x : X) :
    Cell.vector (xs.length+1) (fun i => if i = xs.length then put x else values put xs i) =
      vec put (xs ++ [x]) := by
  rw [vec,List.length_append]
  congr 1
  funext i
  by_cases h : i = xs.length
  · subst i
    simp [values]
  · rw [ite_eq_right h,values,values]
    by_cases hi : i < xs.length
    · rw [List.getElem?_append_left hi]
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
