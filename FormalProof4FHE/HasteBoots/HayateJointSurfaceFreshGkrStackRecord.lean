module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackStart

@[expose] public section
/-! Construct the stacked helper with the submitted count plus three variables. -/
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
def wrappedDepth (n k : Nat) := (BitVec.ofNat 64 n + BitVec.ofNat 64 k).toNat

theorem wrappedDepth_eq (small : n + k < 2 ^ 64) : wrappedDepth n k = n + k := by
  simp only [wrappedDepth,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2^64 by omega),Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt small]

def stackedCell (ptr : Addr) (n : Nat) : Datum :=
  .data 628 none [.pointer ptr none,.bits n,.bits 8]

theorem stacked_record (ops : Locals 22 12 mem after)
    (base₀ : mem (.localSlot 2) = .pointer ptr none)
    (size : mem (.localSlot 3) = .bits n) (small : n+3 < 2^64)
    (width : mem (.localSlot 8) = .bits 8) (log : mem (.localSlot 10) = .bits 3) :
    after (.localSlot 25) = stackedCell ptr (n+3) := by
  obtain ⟨_,hit,run⟩ := ops
  have eq : ∃ m, runLocals 22 12 mem = some m ∧ m (.localSlot 25) = stackedCell ptr (n+3) := by
    rw [←wrappedDepth_eq small,←overwrite base₀,←overwrite size,←overwrite width,←overwrite log]
    exact ⟨_,rfl,rfl⟩
  obtain ⟨_,same,ret⟩ := eq
  rw [runLocals,hit,Option.bind_some,run] at same
  cases same
  exact ret

def stackLogBack : Incoming
  | 2 => some 0
  | 4 => some 2
  | 6 => some 4
  | 8 => some 6
  | 9 => some 8
  | 12 => some 9
  | 16 => some 12
  | 18 => some 16
  | 20 => some 18
  | 22 => some 20
  | j => stackedBack j

theorem StackLog.assembled (service : StackLog lib) (storage : JobStorage lib)
    (view : HelperAt .direct16 2 n root ptr origin)
    (size : origin (.localSlot 3) = .bits depth₀) (small : depth₀+3 < 2^64)
    (prior : Before lib 22 34 origin mem) :
    mem (.localSlot 25) = stackedCell ptr (depth₀+3) ∧
    mem (.localSlot 58) = .pointer (.root (.localSlot 25)) none := by
  have all := prior.walk (back := stackLogBack) (pcs := [0,2,4,6,8,9,12,16,18,20,22,26,29,32])
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨_,check,next⟩ := all.split (pre := [0,2,4]) (rest := [6,8,9,12,16,18,20,22,26,29,32])
  obtain ⟨_,cast₀,rest⟩ := next.split (pre := [6,8,9]) (rest := [12,16,18,20,22,26,29,32])
  obtain ⟨_,pack,tail⟩ := rest.uncons
  obtain ⟨_,path,final⟩ := tail.split (pre := [16,18,20,22,26,29]) (rest := [32])
  obtain ⟨arg,num,w,ok⟩ := service.checked check view size
  obtain ⟨kept,log⟩ := logarithm_value cast₀ ok
  obtain ⟨_,ops,save⟩ := ((storage.protect 12 (by decide)).restrict
    (keep := [25]) (by decide)).exit storage.clean pack (by decide +kernel)
  have made := stacked_record ops ((kept.slot_eq (by decide)).trans arg)
    ((kept.slot_eq (by decide)).trans num) small ((kept.slot_eq (by decide)).trans w) log
  have middle := stable_walk path storage.clean (keep := [25]) (fun j h =>
    (storage.protect j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h
                           rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).restrict
      (by decide)) (by decide +kernel)
  obtain ⟨_,prep,out⟩ := ((storage.protect 32 (by decide)).restrict
    (keep := [25,58]) (by decide)).exit storage.clean final.single (by decide +kernel)
  have last := prep.kept (keep := [25]) (by decide +kernel)
  exact ⟨((save.trans (middle.trans (last.trans (out.thin (by decide))))).slot_eq
    (by decide)).trans made,(out.slot_eq (by decide)).trans
      (prep.set (idx := 12) (len := 2) rfl (fun _ => rfl))⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
