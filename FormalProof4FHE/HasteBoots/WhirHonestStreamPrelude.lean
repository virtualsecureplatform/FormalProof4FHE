module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamRouting

@[expose] public section
/-! Choose a checked audit after adaptive four-root passes on the same shared oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamPrelude
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open NativeRootMessage (Digest)
open WhirHonestLayout (Layout)
open WhirHonestFourRoots (Roots)
open WhirGroupSlots (Blocks)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamProfile (Profile profile)
open WhirHonestNonceScope (Guarded chain blank)
open WhirHonestStreamScalar (Bound ofCost bindCost pureCost)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)
noncomputable section

structure Pass where
  layout : Layout
  ctx : Digest
  initial : Blocks
  later : Digest → Blocks

def draw (p : Pass) := WhirHonestFourRoots.program p.layout p.ctx p.initial p.later

inductive Plan (X : Type) : ℕ → Type
  | done {n} (x : X) : Plan X n
  | more {n} (p : Pass) (next : Roots → Plan X n) : Plan X (n+1)

variable {X : Type} {n : ℕ}

def run : {k : ℕ} → Plan X k → Program X
  | _, .done x => .pure x
  | _, .more p next => OracleProgram.bind (draw p) fun rs => run (next rs)

theorem guard (t : Plan X n) : Guarded (run t) := by
  induction t with
  | done x => exact blank x
  | more p _ ih => exact chain (WhirHonestNonceRoots.initial p.layout p.ctx p.initial p.later) ih

theorem streams (t : Plan X n) (w : World) : Bound w (run t) (n * 2^18) := by
  induction t with
  | done x => exact pureCost w x _
  | @more k p next ih =>
    rw [Nat.succ_mul,Nat.add_comm (k * 2^18)]
    have bound := WhirHonestOuterCost.initial p.layout p.ctx p.initial p.later w
    exact bindCost w (ofCost w (bound.le.trans (WhirHonestWideDimensions.roots p.layout))) ih

theorem output (t : Plan X 2048) (route : X → Request) (r : Profile)
    (same : ∀ x, profile (route x).table.design.c = r) :
    law (event (WhirHonestStreamRouting.program (run t) route) incorrect) ≤ 1 / 2^81 :=
  WhirHonestStreamRouting.routed (run t) route r (guard t) (streams t) same

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamPrelude
