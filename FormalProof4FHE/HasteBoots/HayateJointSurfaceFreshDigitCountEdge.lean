module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitsInstall

@[expose] public section
/-! Relate successful Rust comparisons to the original usize operands. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer Word signal unequal same_value)
open Loop.Wiring (Kept Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open HayateRustMir (Exit)
def checksZero (i j dst slot : Nat) :=
  (methods i).blocks.all fun b =>
    b.number != j || Loop.refers slot (dst+1) (b.endOp.exits (methods i).checked)

theorem OnEdge.equal_words (edge : OnEdge lib i j dst mem after) (top : i < count)
    (test : checksZero i j dst slot = true)
    (computed : signal i j slot mem = some (unequal n k))
    (small : n < 2^64) (bound : k < 2^64) : n = k := by
  obtain ⟨⟨p,_,_,valid,rfl,next,rfl,rfl⟩⟩ := edge
  have jump' := jump (MachineCode.start p.current) (exitOK valid.hit).1 valid.leaves
    (by rw [next]; simp) () (siteHooks i p.raw.number)
  dsimp only at jump'
  rw [valid.aligned.exit,result top,next] at jump'
  have exit : Exit (methods i) p.code (observe p.current)
      (p.code.endOp.exits (methods i).checked) _ (dst+1) := precise jump' ()
  have legal := List.all_eq_true.mp test _ (List.mem_of_find?_eq_some valid.project)
  have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  simp [←num] at legal
  exact same_value small bound ((Loop.actual valid rfl computed).symm.trans
    (Loop.references exit legal))

theorem entered_from (seen : Before lib i dst origin after)
    (cert : tracedInterval i src dst pcs = true) (top : i < count)
    (start : inInterval pcs dst 0 = false) :
    ∃ m, Before lib i src origin m := by
  apply frame_interval (P := fun _ => ∃ m, Before lib i src origin m) seen cert top start
  · exact fun m _ prior _ => ⟨m,prior⟩
  exact fun _ _ _ _ _ _ earlier => earlier

theorem incoming_only (seen : Before lib i dst origin after) (nonzero : dst ≠ 0)
    (top : i < count) (unique : edgeChecks i (fun a b => b != dst || a == src) = true) :
    ∃ m, Before lib i src origin m ∧ OnEdge lib i src dst m after := by
  obtain ⟨d,m,before,edge⟩ := incoming_edge seen nonzero
  have same : d = src := by simpa using edge.allowed top unique
  subst d
  exact ⟨_,before,edge⟩

theorem frame_invariant {P : Nat → Heap → Prop} (seen : Before lib i j origin after)
    (initial : P 0 origin)
    (step : ∀ s t m m', Before lib i s origin m → OnEdge lib i s t m m' →
      P s m → P t m') : P j after := by
  obtain ⟨fuel,depth,post,y,x,ps,_,run,init,p,tail,eq,rfl,idx,rfl⟩ := seen
  clear idx
  induction init using List.reverseRecOn generalizing p tail with
  | nil =>
    subst ps
    obtain ⟨pc,heap,_⟩ := Loop.begins run
    rwa [←Option.some.inj pc,←heap]
  | append_singleton pre q ih =>
    rw [List.append_assoc] at eq
    obtain ⟨valid,more⟩ := Loop.at_tail (pre := pre) run eq
    obtain ⟨next,heap,_⟩ := Loop.begins more
    have here : Before lib i q.number origin q.mem :=
      ⟨_,_,_,_,_,_,Loop.indexAt (Loop.countWith i) pre,run,pre,q,p::tail,eq,rfl,rfl,rfl⟩
    exact step _ _ _ _ here ⟨⟨q,fuel,depth,valid,rfl,next,rfl,heap⟩⟩
      (ih (p := q) (tail := p::tail) eq)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
