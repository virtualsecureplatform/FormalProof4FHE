module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableServices

@[expose] public section
/-!
# Check the producers of final digest values across calls, jumps and drops
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcDigestReturns

open HayateRustSource (sourceBody siteHooks count HashFamily HashOp)
open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuards (separate keeps)
open HayateRustUllbcSeparate (preserved)
open HayateRustUllbcGuardTail (SafeDrop dropped)
open HayateRustUllbcHashSites (raw)
open HayateRustUllbcHashState (Output digest Read service)
open HayateRustUllbcHashCall (output)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef)
open HayateRustUllbcWriteback (paths reply reply_iff)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcRelocate (value push pop back)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
/-- Methods whose return slot is populated by SHAKE or by calling
    another method in this list. The profile selector and the direct
    root-copy path require separate reasoning. -/
def methods : List Nat :=
  [71,123,133,138,142,146,148,150,151,152,159,160,161,162,166,167,168,169,171,172,174]

/-- Candidate locations at which the return slot already contains
    the final digest. The bound only generates a candidate. The
    kernel checks all incoming edges independently of it. -/
def cleanupPath (i : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, j =>
    match source i j with
    | none => false
    | some b =>
      match b.exit with
      | .ret => true
      | .jump k | .drop _ _ k _ => cleanupPath i n k
      | _ => false

def ready (i : Nat) : Option Nat → Bool
  | none => true
  | some j => cleanupPath i 5 j

def childAt (i j : Nat) :=
  (primary (siteHooks i j)).bind fun ref =>
    match target i ref with
    | .body k => some k
    | _ => none

def producer (i j : Nat) (inv : Invocation) : Bool :=
  inv.dest.direct == some 0 &&
    (raw inv.func == some (64,.shake,.reset) ||
      ((childAt i j).any fun k => methods.contains k))

def preserves : End → Bool
  | .jump _ | .ret => true
  | .drop p .. => separate 0 p
  | _ => false

def check (i : Nat) (b : BasicBlock) : Bool :=
  (targets b.exit).all fun pc =>
    !ready i pc ||
      match b.exit with
      | .call inv .. => producer i b.number inv
      | _ => ready i (some b.number) && b.body.all (keeps 0) && preserves b.exit

def valid (i : Nat) : Bool :=
  i < count && (paths i).isEmpty && !ready i (some 0) &&
    (sourceBody i).blocks.all (check i)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 100000 in
theorem verified : methods.all valid = true := by decide +kernel
theorem at_method (sel : i ∈ methods) :
    i < count ∧ paths i = [] ∧ ready i (some 0) = false ∧
    ∀ b ∈ (sourceBody i).blocks, check i b = true := by
  have h := List.all_eq_true.mp verified i sel
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,
    Bool.not_eq_true',List.all_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem built (ok : producer i j inv = true) :
    inv.dest.direct = some 0 ∧
    (raw inv.func = some (64,.shake,.reset) ∨ ∃ ref k,
      primary (siteHooks i j) = some ref ∧ target i ref = .body k ∧ k ∈ methods) := by
  simp only [producer,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at ok
  refine ⟨ok.1,ok.2.imp_right ?_⟩
  intro h
  unfold childAt at h
  cases eq : primary (siteHooks i j) with
  | none => rw [eq] at h; contradiction
  | some ref =>
    rw [eq,Option.bind_some] at h
    cases fn : target i ref <;> rw [fn] at h <;> try contradiction
    exact ⟨_,_,rfl,fn,List.contains_iff_mem.mp h⟩

theorem edge (sel : i ∈ methods) (hit : bb ∈ (sourceBody i).blocks)
    (exit : leave cleanup false after bb.exit = some (pc,out)) (next : ready i pc = true) :
    (∃ inv j u, bb.exit = .call inv j u ∧ producer i bb.number inv = true) ∨
    (ready i (some bb.number) = true ∧ bb.body.all (keeps 0) = true ∧
      preserves bb.exit = true) := by
  have h := List.all_eq_true.mp ((at_method sel).2.2.2 bb hit) pc (destination exit)
  simp only [next,Bool.not_true,Bool.false_or] at h
  cases e : bb.exit <;> rw [e] at h
  case call => exact .inl ⟨_,_,_,rfl,h⟩
  all_goals
    right
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨(Bool.and_eq_true_iff.mp a).1,(Bool.and_eq_true_iff.mp a).2,b⟩

theorem unchanged (safe : SafeDrop cleanup) (plan : preserves e = true)
    (ran : call h i j s mem e = some (after,t,ev))
    (exit : leave cleanup false after e = some (pc,out)) :
    out (.localSlot 0) = mem (.localSlot 0) := by
  cases e <;> try contradiction
  case jump => cases ran; cases exit; rfl
  case drop =>
    cases ran
    rw [leave] at exit
    obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp exit
    cases eq
    exact dropped safe plan done
  case ret =>
    cases ran
    rw [leave] at exit
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp exit
    cases eq
    rfl
theorem relocated (f : HayateRustUllbcHeap.Root → HayateRustUllbcHeap.Root) (d : Output) :
    value f (digest d) = digest d := by
  simp only [digest,value,HayateRustUllbcRelocate.map_eq,List.map_cons,List.map_nil,
    List.map_ofFn,Function.comp_def]

theorem exported (sel : i ∈ methods) (ret : post (.localSlot 0) = digest z) :
    reply i mem xs post = some ⟨digest z,[]⟩ := by
  rw [reply_iff,(at_method sel).2.1,ret]
  refine ⟨?_,.nil⟩
  change (digest z).present = some (value push (digest z))
  rw [relocated]
  rfl

def Produced (read : Read) (v : Datum) : Prop :=
  ∃ msg, v = digest (read .shake msg)

/-- A child returning a digest to this family exports exactly the
    value in its return slot and no mutable argument writes. -/
def Sound (read : Read) (child : Child S) : Prop :=
  ∀ ⦃i s mem xs a t⦄, i ∈ methods → child i s mem xs = some (a,t) →
    Produced read a.value ∧ a.changes = []

abbrev library (p : Local) (orders : Order S) (read : Read) (env : Handler S) :=
  libraryFor p orders (HayateRustUllbcDigestSites.separate (service read) env)

theorem returns
    (sound : Sound read (children (library p orders read env) cleanup fuel depth))
    (sel : i ∈ methods) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (ok : producer i bb.number inv = true)
    (step : invoke (handler (library p orders read env) cleanup fuel depth)
      i bb.number s mem inv = some (out,t,ev)) :
    Produced read (out (.localSlot 0)) := by
  have top := (at_method sel).1
  obtain ⟨dst,reset|⟨ref,k,site,body,_sel⟩⟩ := built ok
  · obtain ⟨_,_,_,msg,_,_,_,_,_,write,_⟩ := output top hit term reset step
    exact ⟨msg,assigned dst write⟩
  obtain ⟨_,_,_,_,_,_,_,ret⟩ := at_site top hit term site body step
  rw [assigned dst ret.assigned]
  rw [ret.lower] at sound
  exact (sound _sel (HayateRustUllbcStack.child_iff.mpr ⟨_,ret.frame⟩)).1
def Holds (read : Read) (i : Nat) (pc : Option Nat) (mem : Heap) :=
  ready i pc = true → Produced read (mem (.localSlot 0))

theorem advance (safe : SafeDrop cleanup)
    (sound : Sound read (children (library p orders read env) cleanup fuel depth))
    (sel : i ∈ methods) (hit : bb ∈ (sourceBody i).blocks)
    (before : Holds read i (some bb.number) mem)
    (ran : block (handler (library p orders read env) cleanup fuel depth)
      cleanup i bb mem s = some r) :
    Holds read i r.pc r.heap := by
  intro next
  obtain ⟨cur,after,body,invoke₀,exit⟩ := completed ran
  rcases edge sel hit exit next with ⟨inv,j,u,term,ok⟩|⟨entry,plan,tail⟩
  · rw [term] at invoke₀ exit
    have eq := (Prod.mk.inj (Option.some.inj exit)).2
    rw [← eq]
    exact returns sound sel hit term ok invoke₀
  rw [unchanged safe tail invoke₀ exit,preserved plan body]
  exact before entry

theorem method (safe : SafeDrop cleanup)
    (sound : Sound read (children (library p orders read env) cleanup fuel depth))
    (sel : i ∈ methods) (before : Holds read i pc mem)
    (ran : run (handler (library p orders read env) cleanup fuel depth)
      cleanup i gas pc mem s = some (out,t)) : Produced read (out (.localSlot 0)) := by
  induction gas generalizing pc mem s with
  | zero =>
    cases pc <;> cases ran
    exact before rfl
  | succ gas ih =>
    cases pc with
    | none => cases ran; exact before rfl
    | some k =>
      obtain ⟨b,step,hit,ok,tail⟩ := HayateRustUllbcDriver.split ran
      rw [← source_number hit] at before
      exact ih (advance safe sound sel (source_mem hit) before ok) tail

theorem nested (p : Local) (orders : Order S) (read : Read) (env : Handler S)
    (safe : SafeDrop cleanup) (fuel depth : Nat) :
    Sound read (children (library p orders read env) cleanup fuel depth) := by
  induction depth with
  | zero => intro i s mem xs a t _ ran; contradiction
  | succ depth ih =>
    intro i s mem xs a t sel ran
    obtain ⟨post,frame⟩ := HayateRustUllbcStack.child_iff.mp ran
    have start : Holds read i (some 0) (HayateRustUllbcMirror.enter i mem xs) := by
      intro ready₀
      rw [(at_method sel).2.2.1] at ready₀
      contradiction
    obtain ⟨msg,eq⟩ := method safe ih sel start frame.executed
    cases Option.some.inj (frame.returned.symm.trans (exported sel eq))
    exact ⟨⟨msg,rfl⟩,rfl⟩

/-- No assumptions on the input heap or serialized message are needed
    for this return shape. Identifying the protocol preimage is separate. -/
theorem returned (safe : SafeDrop cleanup) (sel : i ∈ methods)
    (frame : Frame (library p orders read env) cleanup fuel depth i s mem xs post a t) :
    ∃ msg, post (.localSlot 0) = digest (read .shake msg) ∧
      a = ⟨digest (read .shake msg),[]⟩ := by
  obtain ⟨⟨msg,eq⟩,empty⟩ := nested p orders read env safe fuel (depth+1) sel
    (HayateRustUllbcStack.child_iff.mpr ⟨_,frame⟩)
  refine ⟨msg,?_,?_⟩
  · rw [HayateRustUllbcStackReturn.result frame,eq,relocated]
  cases a
  simp only [Reply.mk.injEq]
  exact ⟨eq,empty⟩
theorem family (sel : i ∈ methods) :
    i ∈ HayateRustSource.digestBodies ∧
      ¬ HayateRustUllbcUnitFrames.IsUnit i ∧ i ≠ HayateRustSource.multiPath.id := by
  have h : methods.all (fun n => HayateRustSource.digestBodies.contains n &&
      decide (¬ HayateRustUllbcUnitFrames.IsUnit n ∧ n ≠ HayateRustSource.multiPath.id)) = true :=
    by decide +kernel
  obtain ⟨body,off⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i sel)
  exact ⟨List.contains_iff_mem.mp body,of_decide_eq_true off⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcDigestReturns
