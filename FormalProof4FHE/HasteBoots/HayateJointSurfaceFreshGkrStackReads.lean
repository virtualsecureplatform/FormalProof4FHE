module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackEntry

@[expose] public section
/-! Read the base depth and evaluate the batch padding and bit count. -/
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
set_option maxRecDepth 135000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

variable {depth₀ gates : Nat}
def paddedWord (k : Nat) : Datum := .bits ((2 ^ Nat.clog 2 k) % 2^64)

def positiveLog : PureFn := fun _ args => do
  let [.bits k] := args | none
  if 0 < k ∧ k < 2^64 then some (.bits k.log2) else none

def depthReg (b : Bool) := if b then 38 else 35

structure BatchDepth (lib : Imports S) (b : Bool) : Prop where
  depth : ReadOnlyAt lib (stackFrame b) 30 (profileReader 0)
  pad : ReadOnlyAt lib (stackFrame b) (stackPC b 65) (wordArgument paddedWord)
  log : ReadOnlyAt lib (stackFrame b) (stackPC b 69) positiveLog

theorem read_profile_word (ok : profileReader d mem xs = some v)
    (ptr₀ : xs[0]? = some (.pointer ptr none))
    (word : (geometryWord ptr d).load mem = some q) : v = q := by
  cases xs with
  | nil => contradiction
  | cons hd tl =>
    have head : hd = .pointer ptr none := Option.some.inj ptr₀
    subst hd
    cases tl with
    | nil => exact Option.some.inj (ok.symm.trans word)
    | cons => contradiction

theorem BatchDepth.read_base (calls : BatchDepth lib b)
    (step : Transition lib (stackFrame b) 30 mem after)
    (view : HelperAt .direct16 3 n root ptr mem) :
    atRow 3 root after ∧ after (.localSlot (depthReg b)) = .bits n := by
  obtain ⟨_,ev,op⟩ := pure_step (d := depthReg b) (fn := 109) step calls.depth
    (by cases b <;> rfl)
  have arg := op.ops.extract (lo := if b then 14 else 11) (len := 1) (dst := depthReg b+1)
    (val := .pointer ptr none) view.arg (by cases b <;> rfl)
    (fun _ h => by rw [←overwrite h];cases b <;> rfl)
  have first := (op.moved 0 (depthReg b+1) (by cases b <;> rfl)).trans (congrArg some arg)
  have data := view.held (row_kept (op.saved [3] (by cases b <;> rfl))) (by decide)
  refine ⟨(row_kept (op.kept (keep := [3]) (by cases b <;> rfl)
    (by cases b <;> decide))).address (by decide) view.root,?_⟩
  exact op.stored.trans (read_profile_word op.answer first data.depth)

theorem BatchDepth.bits (calls : BatchDepth lib b) (fit : k < 2^64)
    (small : Nat.clog 2 k < 64) (arg : mem (.localSlot (digitReg b 5)) = .bits k)
    (base₀ : mem (.localSlot (depthReg b)) = .bits n)
    (path : Walk lib (stackFrame b) [stackPC b 65,stackPC b 69] mem after) :
    after (.localSlot (depthReg b)) = .bits n ∧
    after (.localSlot (stackReg b 143)) = .bits (Nat.clog 2 k) := by
  obtain ⟨m,pad,tail⟩ := path.uncons
  have wire : Wired (stackFrame b) (stackPC b 65) mem [.bits k] [depthReg b] := by
    rw [←overwrite arg]
    cases b <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have bound : 2 ^ Nat.clog 2 k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) small
  obtain ⟨held,size⟩ := calls.pad.wired (d := stackReg b 140) (fn := 442)
    (val := .bits (2 ^ Nat.clog 2 k)) pad (by cases b <;> rfl) wire
    (by cases b <;> decide) (fun _ _ => by simp only [wordArgument,ite_eq_left fit,paddedWord,Nat.mod_eq_of_lt bound])
  have wire' : Wired (stackFrame b) (stackPC b 69) m [.bits (2 ^ Nat.clog 2 k)] [depthReg b] := by
    rw [←overwrite size]
    cases b <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨save,log⟩ := calls.log.wired (d := stackReg b 143) (fn := 501)
    (val := .bits (Nat.clog 2 k)) tail.single (by cases b <;> rfl) wire'
    (by cases b <;> decide) (fun _ _ => by simp only [positiveLog,ite_eq_left (And.intro (Nat.two_pow_pos _) bound),Nat.log2_two_pow])
  exact ⟨((held.trans save).slot_eq List.mem_cons_self).trans base₀,log⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
