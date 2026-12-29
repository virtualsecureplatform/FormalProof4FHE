module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcInteractions

@[expose] public section
/-!
# Obtain monitor operands and executed calls at the same actual heap
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcEvent

open HayateRustUllbc
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcPhases (Phase phases Action ending invocation localStep)
open HayateRustUllbcBlock (beforeExit flush)
open HayateRustUllbcProjection (Hook Layout assignment statements lower callee regular terminator)
open HayateRustUllbcSchedule (schedule Group)
open HayateRustUllbcWords (kept)
open HayateRustSource (releaseLayout siteHooks)
open HayateRustWordFlow (calls)
open HayateRustMir (Callee Statement SiteRef Poll Instruction Rhs)
open HayateRustUllbcCapture (Write collect)
open HayateRustUllbcCall (Service Request Reply prepare respond invoke)
open HayateRustUllbcBlock (tick act)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcMove (take)
open HayateRustUllbcInteractions (Fits Unwrap)
open HayateRustUllbcOperands (Operands atAction arguments)
open HayateRustUllbcSchedule (clear)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d src : Nat} {inv : Invocation} {bb : BasicBlock} {f : Callee}
    {abi : Layout} {hook : Hook} {ds : List Nat} {e : End} {finish : Heap → Heap}
    {ps : List Phase} {ops : List Instruction} {p : Phase} {op : Instruction}
variable {mem after out final : Heap} {lib : Service} {req : Request}
    {args : Operands} {v : Datum} {ref : SiteRef} {log : List Write}
    {how : Poll} {job : Option SiteRef} {cleanup : Dispose} {check : Bool}
    {pc : Option Nat} {endMem : Heap}
structure Completed (lib : Service) (mem : Heap) (inv : Invocation)
    (req : Request) (after out : Heap) : Prop where
  moved : prepare mem inv = some (req,after)
  applied : ∃ reply v changed, respond lib after req = some reply ∧
    reply.value.present = some v ∧
    HayateRustUllbcEffects.effects after req.values reply.changes = some changed ∧
    HayateRustUllbcStore.write changed inv.dest v = some out

theorem completed (ok : (invoke lib mem inv).map Prod.snd = some out) :
    ∃ req after, Completed lib mem inv req after out := by
  obtain ⟨⟨v,post⟩,run,eq⟩ := Option.map_eq_some_iff.mp ok
  change post = out at eq
  subst post
  obtain ⟨req,current,r,changed,pr,h,g,f,w⟩ := HayateRustUllbcCall.invoked run
  exact ⟨req,current,pr,r,v,changed,h,g,f,w⟩

/-- Evidence of the concrete operation. An inspection and its following
    invocation use exactly the same moved arguments, even when values
    are passed by reference. -/
inductive Event (lib : Service) (mem out : Heap) (p : Phase) :
    Instruction → Operands → Heap → Prop
  | call {inv : Invocation} {req : Request} {mid : Heap} {d : Nat} {ref : SiteRef}
      {how : Poll} {job : Option SiteRef}
      (shape : p.action = .invoke inv)
      (ran : Completed lib (clear mem p.dead) inv req mid out) :
      Event lib mem out p (.invoke ref d how job) (.call req) mid
  | visit {inv : Invocation} {req : Request} {mid dest : Heap} {ref : SiteRef}
      (shape : p.action = .inspect inv) (same : out = clear mem p.dead)
      (ran : Completed lib out inv req mid dest) :
      Event lib mem out p (.visit ref) (.call req) mid
  | unwrap {inv : Invocation} {req : Request} {mid dest : Heap} {d : Nat}
      (shape : p.action = .inspect inv) (same : out = clear mem p.dead)
      (kind : Unwrap inv d) (ran : Completed lib out inv req mid dest) :
      Event lib mem out p (.unwrap d) (.call req) mid
  | result {ref : SiteRef} {v : Datum}
      (shape : p.action = .emit) (same : out = clear mem p.dead)
      (ret : (out (.localSlot 0)).present = some v) :
      Event lib mem out p (.visit ref) (.result v) out
  | compare {dst : Place} {x y : Operand} {m n d : Nat} {ref : SiteRef}
      {next mid : Heap}
      (shape : p.action = .localStep (.assign dst (.binary .ne x y)))
      (first : take (clear mem p.dead) x = some (.bits m,next))
      (second : take next y = some (.bits n,mid)) :
      Event lib mem out p (.invoke ref d .expectFalse none) (.compare m n) mid

theorem Event.at_action (ev : Event lib mem out p op args after) :
    atAction (clear mem p.dead) p.action = some (args,after) := by
  cases ev with
  | call shape ran =>
    rw [shape,atAction,ran.moved]
    rfl
  | visit shape same ran | unwrap shape same _ ran =>
    rw [shape,atAction,← same,ran.moved]
    rfl
  | result shape same ret => rw [shape,atAction,← same,ret]; rfl
  | compare shape first second =>
    simp only [shape,atAction,first,Option.bind_eq_bind,Option.bind_some,second]
    rfl

theorem Event.arguments_at (ev : Event lib mem out p op args after)
    (pos : (phases i bb)[k]? = some p) : arguments i bb k mem = some (args,after) := by
  simp only [arguments,pos]
  exact ev.at_action

theorem Event.worker {ref₀ : SiteRef} (ev : Event lib mem out p (.invoke ref d how (some ref₀)) args after) :
    ∃ request, args = .call request := by
  cases ev
  exact ⟨_,rfl⟩

theorem bits {n : Nat} (h : v.bits? = some n) : v = .bits n := by
  cases v <;> cases h <;> rfl

theorem comparison {dst : Place} {x y : Operand}
    (ok : tick lib mem ⟨ds,.localStep (.assign dst (.binary .ne x y))⟩ = some out) :
    ∃ args after, Event lib mem out ⟨ds,.localStep (.assign dst (.binary .ne x y))⟩
      (.invoke ref d .expectFalse none) args after := by
  change HayateRustUllbcRvalue.assign (clear mem ds) dst (.binary .ne x y) = some out at ok
  rw [HayateRustUllbcRvalue.assign] at ok
  obtain ⟨_,eq,_⟩ := Option.bind_eq_some_iff.mp ok
  rw [HayateRustUllbcRvalue.evaluate,HayateRustUllbcRvalue.binary] at eq
  obtain ⟨⟨a,next⟩,first,eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨⟨b,mid⟩,second,eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨u,r,eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨v,s,_⟩ := Option.bind_eq_some_iff.mp eq
  rw [bits r] at first
  rw [bits s] at second
  exact ⟨_,_,.compare rfl first second⟩

theorem immediate (ok : collect lib [⟨[],.invoke inv⟩] out = some (log,final)) :
    ∃ req after dest, Completed lib out inv req after dest := by
  obtain ⟨dest,_,h,_⟩ := HayateRustUllbcCapture.first ok
  obtain ⟨req,after,ran⟩ := completed (lib := lib) (mem := out) (inv := inv) (out := dest) h
  exact ⟨req,after,dest,ran⟩

theorem returned (ok : leave cleanup check out .ret = some (pc,endMem)) :
    ∃ v, (out (.localSlot 0)).present = some v := by
  rw [leave] at ok
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp ok
  rw [HayateRustUllbcExit.result] at read
  obtain ⟨v,hit,_⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨v,hit⟩

theorem observed (paired : Fits e finish (p :: ps) (op :: ops))
    (ok : tick lib mem p = some out) (rest : collect lib ps out = some (log,final))
    (exit : leave cleanup check (finish final) e = some (pc,endMem))
    (other : ∀ d rhs, op ≠ .put d rhs) :
    ∃ args after, Event lib mem out p op args after := by
  cases paired with
  | put => exact (other _ _ rfl).elim
  | compare => exact comparison ok
  | @call ds inv =>
    obtain ⟨req,after,exec⟩ := completed (lib := lib) (mem := clear mem ds)
      (inv := inv) (out := out) ok
    exact ⟨_,_,.call rfl exec⟩
  | inspect =>
    obtain ⟨req,after,dest,exec⟩ := immediate rest
    exact ⟨_,_,.visit rfl (Option.some.inj ok.symm) exec⟩
  | extract kind =>
    obtain ⟨req,after,dest,exec⟩ := immediate rest
    exact ⟨_,_,.unwrap rfl (Option.some.inj ok.symm) kind exec⟩
  | emit ret idle =>
    cases rest
    rw [ret,idle] at exit
    obtain ⟨v,hit⟩ := returned exit
    exact ⟨_,_,.result rfl (Option.some.inj ok.symm) hit⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcEvent
