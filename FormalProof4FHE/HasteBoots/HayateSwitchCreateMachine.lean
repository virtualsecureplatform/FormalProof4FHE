module
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateFill

@[expose] public section
/-! Successful file I/O and the sample loop. A borrowed byte prefix has its own slot because the old contents of the block are never observed. -/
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

namespace Creation
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open HayateTape (Word)
open CanonicalByteMask (decode)
open Parameters (limb)
open Material (Data V bytes chunks file ok globals wordCall pieces)


structure IOState where
  tape : Supply
  written : Bytes
  flushed : Bool

abbrev Local := Locals Data IOState
abbrev Step := Option (V × Local)
abbrev Entry := Code.Entry Data IOState

def scratch := Code.sampleSetup.locals.length

def slice (p : ℕ) (r : V) (m : Local) : Step := do
  let .vector n _ := m.slots p | none
  let .word len := r.field 0 | none
  if len ≤ n then some (.ptr scratch,m.write scratch (.custom (.allocated len))) else none

def invokeFill (p : ℕ) (tuple : V) (m : Local) : Step := do
  let .ptr q := tuple.field 0 | none
  let .custom (.allocated len) := m.slots q | none
  let (r,buf,s) ← fill m.state.tape len (m.slots p)
  pure (r,{m.write q buf with state := {m.state with tape := s}})

def nextChunk (p : ℕ) (m : Local) : Step :=
  match m.slots p with
  | .custom (.chunks []) => some (.absent,m)
  | .custom (.chunks (y::ys)) => some (.present (bytes y),m.write p (chunks ys))
  | _ => none

def writeAllBytes (p : ℕ) (buf : Bytes) (m : Local) : Step := do
  let .custom (.file _) := m.slots p | none
  pure (ok .absent,{m with state := {m.state with written := m.state.written ++ buf}})

def flush (p : ℕ) (m : Local) : Step := do
  let .custom (.file _) := m.slots p | none
  pure (ok .absent,{m with state := {m.state with flushed := true}})

def sampleCall : Calls Data IOState := fun id args m =>
  match id,args with
  | 30,[.vector n _] => some (.word n,m)
  | 31,[.ptr p] => flush p m
  | 32,[.word a,.word b] => some (.word (min a b),m)
  | 33,[.ptr p,r] => slice p r m
  | 34,[v] | 35,[v] => some (v,m)
  | 19,[.custom (.bytes buf),.word 8] => some (chunks (pieces buf),m)
  | 21,[.ptr p] => nextChunk p m
  | 39,[.ptr p,.custom (.bytes buf)] => writeAllBytes p buf m
  | _,[.ptr p,tup] => if id = Machine.fnMut then invokeFill p tup m else none
  | _,_ => (wordCall id args).map (·,m)

def sampleVM : Machine Data IOState := ⟨globals,sampleCall⟩

def block : V := .vector 16384 fun _ => .word 0
def writer := file []

def work (cap : V) (t : Supply) (x : Bytes) (n : ℕ) : Entry :=
  ⟨1,[(1,cap),(2,writer),(3,.word n),(4,block)],⟨t,x,false⟩⟩

def scan (cap : V) (t : Supply) (x : Bytes) (n : ℕ) (ws : List Word) : Entry :=
  let e := work cap t x n
  ⟨27,(32,chunks (ws.map wordBytes))::e.live,e.state⟩

theorem initial (cap : V) (t : Supply) (n : ℕ) :
    (work cap t [] n).has (Code.invoke sampleVM Code.sampleSetup 1 [cap,writer,.word n] ⟨t,[],false⟩) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem terminate (cap : V) (t : Supply) (x : Bytes) (b : Bank Data) :
    sampleVM.run Code.sampleSetup ((work cap t x 0).start b) 5 =
      .returned (ok .absent) ⟨t,x,true⟩ := rfl

end Creation

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
