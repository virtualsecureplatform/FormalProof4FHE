module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupBody
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExecuted

@[expose] public section
/-! The Boolean witness-group test reads all three directory slices. The only external operations are their lengths and digest equality. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateSwitch.Source HayateRustUllbc
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace Caller
open NativeBatch.Engine
open NativeRootMessage (Digest)
namespace Raw.Group
structure Args where
  trees : ArrayView
  slots : ArrayView
  counts : ArrayView
  early : ℕ
  keys : ℕ
  late : ℕ

def engine : Machine Item Unit where
  globals := NativeBatch.Engine.empty
  call id args m := match id,args with
    | 878,[.vector n _] | 879,[.vector n _] => some (.word n,m)
    | 880,[.custom (.digest x),.custom (.digest y)] => some (.flag (decide (x = y)),m)
    | _,_ => none

def code : Code Item Unit := ⟨witness,engine⟩
abbrev Point := Site Item Unit

namespace Args
variable (a : Args)

def inputs : Live Item :=
  [(1,a.trees.cell),(2,a.slots.cell),(3,a.counts.cell),(4,.word a.early),
    (5,.word a.keys),(6,.word a.late)]

def start : Point := ⟨0,a.inputs,()⟩
def test (pc : ℕ) : Point := ⟨pc,(7,.word a.trees.len)::a.inputs,()⟩

def size := a.early + a.late
def position (s : ℕ) := if s < a.early then s else s + a.keys
def ordered :=
  0 < a.early ∧ a.early ≤ a.trees.len ∧ a.keys ≤ a.trees.len - a.early ∧
  a.late = a.trees.len - a.early - a.keys ∧ a.slots.len = a.trees.len ∧
  a.counts.len = a.trees.len

def keep (s : ℕ) : Live Item :=
  (34,.word a.size)::(37,.word s)::a.inputs

def step (s : ℕ) : Point := ⟨20,a.keep s,()⟩
end Args

def Yields (s : Point) (P : Prop) := code.agrees s (.flag true) () P
def Requires (s : Point) (P : Prop) (t : Point) :=
  (P → code.leads s t) ∧ (¬P → Yields s False)

variable {s t u : Point} {P Q : Prop}

theorem Requires.change (h : Requires s P t) (p : P ↔ Q) : Requires s Q t :=
  propext p ▸ h

theorem Requires.trans (h : Requires s P t) (next : Requires t Q u) : Requires s (P ∧ Q) u := by
  refine ⟨fun ok => (h.1 ok.1).trans (next.1 ok.2),fun bad => ?_⟩
  by_cases p : P
  · exact (h.1 p).agree (next.2 fun q => bad ⟨p,q⟩)
  exact h.2 p

theorem Requires.yields (h : Requires s P t) (next : P → Yields t Q) : Yields s (P ∧ Q) := by
  by_cases p : P
  · exact ((h.1 p).agree (next p)).change (by simp [p])
  exact Code.agrees.change (h.2 p) (by simp [p])

def failed (pc : ℕ) : Point := ⟨pc,[],()⟩

theorem check {pc : ℕ} {b : Bool} (n : ℕ)
    (run : ∀ m, code.run s m n =
      .atBlock (if b then pc else t.pc) (code.atSite s m n))
    (kept : ∀ m, t.holds (code.atSite s m n))
    (no : ∀ m, code.run (failed pc) m 2 = .returned (.flag false) ()) :
    Requires s (¬b = true) t := by
  have br : code.split s (b = true) (failed pc) t :=
    Code.branch n run (fun _ => ⟨rfl,trivial⟩) kept
  refine ⟨br.2,fun bad => (br.1 (not_not.mp bad)).agree ?_⟩
  exact (Code.ends 2 no).change (by simp)

end Raw.Group

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
