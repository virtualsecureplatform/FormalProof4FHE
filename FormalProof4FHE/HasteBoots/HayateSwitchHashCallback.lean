module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashScalar

@[expose] public section
/-! The two callbacks used by sparse::leaves. One initializes the
eight byte vectors, the other is invoked once per tail column. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)
open Wire

namespace Hashing
variable {n d width : ℕ}


def makeBuffer (width i : ℕ) : Option Message := do
  let allocate : ℕ → List V → Option V := fun id xs =>
    match id,xs with
    | 62,[.word _] => some (.custom (.bytes []))
    | _,_ => none
  let .custom (.bytes buf) ← Code.evaluate (Code.plain allocate) Code.makeBuffer 2
    [.pair (.word width) .empty,.pair (.word i) .empty] | none
  return buf

def initBuffers (width : ℕ) := (List.range 8).mapM (makeBuffer width)

theorem buffers_eq (width : ℕ) : initBuffers width = some (List.replicate 8 []) := by rfl

def stepVM (api : Backend) : Machine Data (List Message) :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 428,[.word i,.custom (.raw ys)] =>
      (one api i ys).map fun r => (r.1,{m with state := m.state ++ r.2})
    | _,_ => none⟩

def step (api : Backend) (x : ColumnData) : Option (Digest × Message) := do
  let (.custom (.digest r),[u]) ← Code.eval (stepVM api) Code.leafStep 2
    [.absent,.pair (.pair (.word x.1) (.custom (.raw x.2))) .empty] [] | none
  return (r,u)

def item (x : ColumnData) := message x.1 x.2.length x.2

theorem step_eq (api : Backend) (x : ColumnData) :
    step api x = some (api.hash (item x),item x) := by
  let args : List V := [.absent,.pair (.pair (.word x.1) (.custom (.raw x.2))) .empty]
  let m := Code.before (stepVM api) Code.leafStep 0 args []
  have call : Code.invoke (stepVM api) Code.leafStep 1 args [] = Code.resume 0 2
      ((one api x.1 x.2).map fun r => (r.1,{m with state := [] ++ r.2})) := by rfl
  rw [one_eq] at call
  unfold step Code.eval
  rw [Code.invoke_add _ _ 1 1,call]
  rfl

def sequential (api : Backend) (xs : List ColumnData) : Option Merkle.Hashes := do
  let ys ← xs.mapM (step api)
  return (ys.map Prod.fst,ys.map Prod.snd)

theorem sequential_eq (api : Backend) (xs : List ColumnData) :
    sequential api xs = some ((xs.map item).map api.hash,xs.map item) := by
  have eq : xs.mapM (step api) = some (xs.map fun x => (api.hash (item x),item x)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons,step_eq,ih]
  simp [sequential,eq,List.map_map,Function.comp_def]

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
