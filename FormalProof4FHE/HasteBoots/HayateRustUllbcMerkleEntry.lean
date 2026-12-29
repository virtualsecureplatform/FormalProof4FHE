module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSliceServices

@[expose] public section
/-!
# Carry the borrowed Merkle inputs through successful Rust executions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleEntry

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports handler)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcSliceServices (install)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcMove (take)
open HayateRustUllbcStore (replace)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields (edit edited)
open HayateRustUllbcTableBorrows (reborrow)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {base mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {eval : Eval} {req : Request} {cur : Heap}
    {x y z : Nat} {v : Datum} {addr : Address}
abbrev method := multiPath.id

theorem top : method < count := by decide +kernel

def raw (j : Nat) : BasicBlock := (source method j).getD ⟨j,[],.ret⟩

def Accept (h : Handler S) (cleanup : Dispose) (gas : Nat) (pc : Option Nat)
    (mem : Heap) (s : S) : Prop :=
  ∃ post t, run h cleanup method gas pc mem s = some (post,t) ∧ post (.localSlot 0) = .bits 1

theorem proceed (ok : Accept h cleanup gas (some j) mem s) :
    ∃ n r, n < gas ∧ block h cleanup method (raw j) mem s = some r ∧
      Accept h cleanup n r.pc r.heap r.state := by
  obtain ⟨post,t,ran,yes⟩ := ok
  cases gas with
  | zero => contradiction
  | succ n =>
    obtain ⟨_,r,pos,step,tail⟩ := HayateRustUllbcDriver.split ran
    exact ⟨n,r,Nat.lt_succ_self _,by rw [raw,pos]; exact step,post,t,tail,yes⟩

theorem end_value (ok : Accept h cleanup gas none mem s) :
    mem (.localSlot 0) = .bits 1 := by
  obtain ⟨post,t,ran,yes⟩ := ok
  rw [run] at ran
  cases ran
  exact yes

theorem tested {b : Bool}
    (term : bb.exit = .bool (.move (.slot d 2098)) x y)
    (body : bb.body.foldlM step mem = some after)
    (bit : after (.localSlot d) = .bits b.toNat)
    (ran : block h cleanup method bb mem s = some r) :
    r.pc = some (if b then x else y) ∧ r.heap = replace after (.localSlot d) .vacant ∧
      r.state = s := by
  obtain ⟨cur,out,done,called,last⟩ := completed ran
  rw [body] at done
  cases done
  rw [term] at called last
  obtain ⟨eq,st,_⟩ := (show after = out ∧ s = r.state ∧ none = r.receipt from
    by simpa only [call,Option.some.injEq,Prod.mk.injEq] using called)
  subst out
  have read : HayateRustUllbcExit.readBits after (.move (.slot d 2098)) =
      some (b.toNat,replace after (.localSlot d) .vacant) := by
    have arg : HayateRustUllbcHeap.operand after (.move (.slot d 2098)) =
        some (.bits b.toNat) := by
      change (after (.localSlot d)).present = _
      rw [bit]
      rfl
    rw [HayateRustUllbcExit.readBits,take,arg]
    rfl
  rw [leave,read] at last
  cases b <;> exact ⟨(Prod.mk.inj (Option.some.inj last)).1.symm,
    (Prod.mk.inj (Option.some.inj last)).2.symm,st.symm⟩
/-- Arguments of the Merkle checker. Only the array of indices is
    read during the prefix. Leaves and proof stay borrowed. -/
structure Layout where
  root : Address
  height : Nat
  indices : Address
  ids : List Nat
  digests : Address
  size : Nat
  proof : Address

variable {l : Layout}

namespace Layout

def args (l : Layout) : List Datum :=
  [.pointer l.root none,.bits l.height,.pointer l.indices (some l.ids.length),
    .pointer l.digests (some l.size),.pointer l.proof none]

def params (l : Layout) : List (Nat × Datum) :=
  [(1,.pointer (address push l.root) none),(2,.bits l.height),
    (3,.pointer (address push l.indices) (some l.ids.length)),
    (4,.pointer (address push l.digests) (some l.size)),
    (5,.pointer (address push l.proof) none)]

structure Valid (l : Layout) (base : Heap) : Prop where
  height : l.height < 2^64
  count : l.ids.length < 2^64
  size : l.size < 2^64
  words : ∀ x ∈ l.ids, x < 2^64
  loaded : (Address.slice l.indices l.ids.length).load base = some (.array (l.ids.map Datum.bits))

end Layout

structure Context (base : Heap) (l : Layout) (mem : Heap) : Prop where
  valid : l.Valid base
  image : Mirror base mem
  root : mem (.localSlot 1) = .pointer (address push l.root) none
  height : mem (.localSlot 2) = .bits l.height
  ids : mem (.localSlot 3) = .pointer (address push l.indices) (some l.ids.length)
  leaves : mem (.localSlot 4) = .pointer (address push l.digests) (some l.size)
  proof : mem (.localSlot 5) = .pointer (address push l.proof) none

theorem initial (ok : l.Valid base) : Context base l (enter method base l.args) :=
  ⟨ok,mirror _ _ _,rfl,rfl,rfl,rfl,rfl⟩

theorem Context.ready (ctx : Context base l mem) : edit mem l.params = mem := by
  simp only [edit,Layout.params,List.foldl_cons,List.foldl_nil]
  rw [overwrite ctx.root,overwrite ctx.height,overwrite ctx.ids,overwrite ctx.leaves,
    overwrite ctx.proof]

theorem Context.preserve (ctx : Context base l mem) (out : Heap) (im : Mirror base out)
    (h₁ : out (.localSlot 1) = .pointer (address push l.root) none)
    (h₂ : out (.localSlot 2) = .bits l.height)
    (h₃ : out (.localSlot 3) = .pointer (address push l.indices) (some l.ids.length))
    (h₄ : out (.localSlot 4) = .pointer (address push l.digests) (some l.size))
    (h₅ : out (.localSlot 5) = .pointer (address push l.proof) none) :
    Context base l out :=
  ⟨ctx.valid,im,h₁,h₂,h₃,h₄,h₅⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleEntry
