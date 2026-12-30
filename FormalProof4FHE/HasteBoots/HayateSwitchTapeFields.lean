module
public import FormalProof4FHE.HasteBoots.HayateSwitchFieldArray
public import FormalProof4FHE.HasteBoots.HayateSwitchTapePack

@[expose] public section
/-! Execute fields for any number of scalars. Each iteration exposes
the basis coordinates to pack. The bind call consumes the completed
buffer and updates the caller's tape. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Transcript
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)

abbrev Update (X : Type) := Cursor → ℕ → X → Option Cursor

def changeTape (p : ℕ) (m : Locals Data Cursor) (f : Cursor → Option Cursor) :
    Option (Val × Locals Data Cursor) := do
  let s ← extract (m.slots p) m.state
  let t ← f s
  pure (.absent,{m.write p (receiver t.state) with state := t})

def fieldVM (append : Bytes → List Raw → Option Bytes)
    (commit : Update Bytes) : Machine Data Cursor :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 5,[.custom (.elements ys)] => some (.word ys.length,m)
    | 62,[.word _] => some (.custom (.bytes []),m)
    | 63,[.custom (.elements ys)] => some (.custom (.elements ys),m)
    | 64,[.ptr p] =>
      match m.slots p with
      | .custom (.elements []) => some (.absent,m)
      | .custom (.elements (x::ys)) => some (.present (.custom (.element x)),
          m.write p (.custom (.elements ys)))
      | _ => none
    | 65,[v] => some (v,m)
    | 66,[.custom (.element x)] =>
      (FieldArray.view (.custom (.limbs (List.ofFn (sextic x))))).map (·,m)
    | 67,[.custom (.limbs ys),.ptr p] => do
      let .custom (.bytes buf) := m.slots p | none
      let zs ← append buf ys
      pure (.absent,m.write p (.custom (.bytes zs)))
    | 30,[.ptr p,.word tag,.custom (.bytes ys)] => changeTape p m (commit · tag ys)
    | _,_ => none⟩

def concatenated (buf : Bytes) (ys : List Raw) := some (buf ++ Serialize.bytes ys)
def committed (H : Hash) (s : Cursor) (tag : ℕ) (ys : Bytes) :=
  some (s.feed H [⟨Fin.ofNat 256 tag,ys⟩])

theorem pack_spec : pack = concatenated := funext fun _ => funext fun _ => pack_eq _ _
theorem bind_spec (H : Hash) : bind H = committed H :=
  funext fun _ => funext fun _ => funext fun _ => bind_eq _ _ _ _

def filling (s : Cursor) (tag : ℕ) (buf : Bytes) (xs : List K) : Live Data :=
  [(1,Code.borrow Code.fields),(2,.word tag),(4,.custom (.bytes buf)),
    (10,.custom (.elements xs)),(Code.fields.locals.length,receiver s.state)]

theorem field_loop (H : Hash) (s : Cursor) (tag : ℕ) (buf : Bytes) (xs : List K) :
    let t := s.feed H [⟨Fin.ofNat 256 tag,buf ++ Wire.fields (xs.map sextic)⟩]
    Code.Ensures (fieldVM concatenated (committed H)) Code.fields 9 (5*xs.length+5)
      (filling s tag buf xs) s (some (.absent,receiver t.state,t)) := by
  dsimp only
  induction xs generalizing buf with
  | nil =>
    rw [List.map_nil,Wire.fields,List.flatMap_nil,List.append_nil]
    intro b
    rfl
  | cons x xs ih =>
    have eq : Wire.fields ((x::xs).map sextic) =
        Serialize.bytes (List.ofFn (sextic x)) ++ Wire.fields (xs.map sextic) := by
      rw [Serialize.extension,List.map_cons,Wire.fields,List.flatMap_cons]
      rfl
    rw [eq,← List.append_assoc,List.length_cons,
      show 5*(xs.length+1)+5 = 5+(5*xs.length+5) by omega]
    intro b
    exact (ih (buf ++ Serialize.bytes (List.ofFn (sextic x)))).advance 5
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def fields (H : Hash) (s : Cursor) (tag : ℕ) (xs : List K) : Option Cursor := do
  let (_,v,t) ← Code.mutate (fieldVM pack (bind H)) Code.fields (4+(5*xs.length+5))
    [Code.borrow Code.fields,.word tag,.custom (.elements xs)] (receiver s.state) s
  extract v t

theorem fields_eq (H : Hash) (s : Cursor) (tag : ℕ) (xs : List K) :
    fields H s tag xs = some (s.feed H [fieldFrame (Fin.ofNat 256 tag) xs]) := by
  let t := s.feed H [fieldFrame (Fin.ofNat 256 tag) xs]
  have run : Code.mutate (fieldVM concatenated (committed H)) Code.fields (4+(5*xs.length+5))
      [Code.borrow Code.fields,.word tag,.custom (.elements xs)] (receiver s.state) s =
      some (.absent,receiver t.state,t) := (field_loop H s tag [] xs).advance 4
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [fields,pack_spec,bind_spec,run]
  rfl

def absorbed (H : Hash) (s : Cursor) (tag : ℕ) (xs : List K) :=
  some (s.feed H [fieldFrame (Fin.ofNat 256 tag) xs])

theorem fields_spec (H : Hash) : fields H = absorbed H :=
  funext fun _ => funext fun _ => funext fun _ => fields_eq _ _ _ _

end Transcript

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
