module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderCount
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderFixed

@[expose] public section
/-! Array views carry the exact initialized words. Reconstruct
each vector only when its length fits the target usize. -/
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

open NativePrefixCodec (Codec readCount Vector)

def values (put : Put X) (xs : List X) : ℕ → V := fun i => (xs[i]?.map put).getD .empty
def vec (put : Put X) (xs : List X) : V := .vector xs.length (values put xs)
def putVec (put : Put X) (xs : Vector X) := vec put xs.val

def collect (get : Read X) (n : ℕ) (f : ℕ → V) : Option (List X) :=
  (List.ofFn fun i : Fin n => f i.val).mapM get

def checked (xs : List X) : Option (Vector X) :=
  if h : xs.length < 2^64 then some ⟨xs,h⟩ else none

def readVec (get : Read X) : Read (Vector X)
  | .vector n f => (collect get n f).bind checked
  | _ => none

variable {put : Put X} {get : Read X}

theorem mapM_map (ok : ∀ x, get (put x) = some x) (xs : List X) :
    (xs.map put).mapM get = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,ok,ih]
    rfl

theorem collect_eq (ok : ∀ x, get (put x) = some x) (xs : List X)
    (f : ℕ → V) (h : ∀ i : Fin xs.length, f i.val = put (xs.get i)) :
    collect get xs.length f = some xs := by
  rw [collect,show (fun i : Fin xs.length => f i.val) = put ∘ xs.get from funext h,
    ← List.map_ofFn,List.ofFn_get,mapM_map ok]

theorem read_vec (ok : ∀ x, get (put x) = some x) (xs : List X) :
    readVec get (vec put xs) = checked xs := by
  have h : ∀ i : Fin xs.length, values put xs i.val = put (xs.get i) := by
    intro i
    rw [values,List.getElem?_eq_getElem i.isLt]
    rfl
  rw [vec,readVec,collect_eq ok xs _ h,Option.bind_some]

theorem roundtrip (ok : ∀ x, get (put x) = some x) (xs : Vector X) :
    readVec get (putVec put xs) = some xs := by
  rw [putVec,read_vec ok,checked,dite_eq_left xs.property]

theorem count_length (c : Codec X) {bs rest : Octets} {n : ℕ} {xs : List X}
    (ok : readCount c n bs = some (xs,rest)) : xs.length = n := by
  induction n generalizing xs bs with
  | zero => cases ok; rfl
  | succ i ih =>
    rw [readCount] at ok
    obtain ⟨⟨x,t⟩,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨ys,s⟩,k,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact congrArg Nat.succ (ih k)

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
