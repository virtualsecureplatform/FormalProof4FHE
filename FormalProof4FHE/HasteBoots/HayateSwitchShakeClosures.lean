module
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeScalar
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeHashParallel

@[expose] public section
/-! The three closures used by hash_8x run on snapshots of the borrowed
arrays. Their arguments are taken from the actual call tuples. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest)
open Wire

namespace Shake

def bytes (x : Input) : V := .custom (.bytes x)
def raw (d : Digest) : V := .custom (.raw d)

def lanes (f : ℕ → V) : V := .vector 8 f

def lengthVM : Machine Data Unit := Code.plain fun id args =>
  match id,args with
  | 88,[.custom (.bytes x)] => some (.word x.length)
  | _,_ => none

def equal (cap x : V) : Option Bool := do
  let .flag b ← Code.evaluate lengthVM Code.shakeEqual 4 [cap,wrap x] | none
  pure b

theorem equal_eq (f : ℕ → Input) (x : Input) :
    equal (wrap (lanes (bytes ∘ f))) (bytes x) = some (decide (x.length = (f 0).length)) := by
  rfl

def digest (v : V) : Option Digest :=
  match v.field 0 with
  | .custom (.raw d) => some d
  | _ => none

def pack (cap : V) (i : Fin 8) : Option Digest := do
  let v ← Code.evaluate (Code.plain fun _ _ => none) Code.shakeWrap 2
    [cap,wrap (.word i.val)]
  digest v

theorem pack_eq (f : ℕ → Digest) (i : Fin 8) :
    pack (wrap (lanes (raw ∘ f))) i = some (f i.val) := by
  fin_cases i <;> rfl

def scalarCall (H : Hash) : Calls Data (List Input) := fun id args m =>
  match id,args with
  | 86,[] => new.map (·,m)
  | 87,[.ptr k,.custom (.bytes x)] => do
    let buf ← unpack (m.slots k)
    let buf' ← append buf x
    pure (.empty,m.write k (engine buf'))
  | 90,[.ptr k] => do
    let buf ← unpack (m.slots k)
    let (d,next,log) ← finish H buf
    pure (result d,{ m.write k (engine next) with state := m.state ++ log })
  | _,_ => none

def single (H : Hash) (cap : V) (i : Fin 8) : Option (Digest × List Input) := do
  let (v,log) ← Code.eval ⟨Code.sexticGlobal,scalarCall H⟩ Code.shakeSingle 5
    [cap,wrap (.word i.val)] []
  pure (← digest v,log)

theorem single_eq (H : Hash) (f : ℕ → Input) (i : Fin 8) :
    single H (wrap (lanes (bytes ∘ f))) i = some (H (f i.val),[f i.val]) := by
  fin_cases i <;> rfl

end Shake
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
