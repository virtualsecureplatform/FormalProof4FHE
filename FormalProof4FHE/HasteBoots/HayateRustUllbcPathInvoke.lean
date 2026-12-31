module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathReplies

@[expose] public section
/-!
# Preservation of live scalar operands across Merkle and vector calls
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathInvoke

open HayateRustSource (sourceBody count siteHooks releaseLayout)
open HayateRustUllbc (BasicBlock End Invocation Step Place Operand Value BinOp)
open HayateRustUllbcHeap (Heap Datum Root Address operand)
open HayateRustUllbcMerkleEntry (method raw top)
open HayateRustUllbcStore (replace write store)
open HayateRustUllbcDriver (Handler Next Receipt block)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcCall (Request Reply Service prepare invoke)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcRvalue (step assign evaluate ascribe binary borrow calculate)
open HayateRustUllbcPhases (phases instructions Phase Action)
open HayateRustUllbcBlock (tick act beforeExit)
open HayateRustUllbcSchedule (clear schedule)
open HayateRustUllbcMove (take takeAll original)
open HayateRustUllbcPathWalk (Facts Copied Walk Recorded)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {mem after post out cur : Heap} {bb : BasicBlock} {term : End}
    {x y : Operand} {v w : Datum} {src : Place} {rhs : Value} {st : Step}
    {svc : Service} {ph : Phase} {i j k d t n : Nat} {xs : List Operand}
    {vs : List Datum} {inv : Invocation} {r : Next S} {pc : Option Nat}
    {cleanup : Dispose} {s : S} {h : Handler S}

open HayateRustUllbcReceipt (atState)
open HayateRustUllbcFixedCalls (site)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcTableServices (Eval)
open HayateRustUllbcHashState (Read)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcPathWalk (PathRun)
variable {codec : Codec} {eval : Eval} {p : Local} {orders : Order S} {read : Read}
    {env : Handler S} {fuel depth : Nat} {req : Request} {ans : Reply}
local notation "run₀" => PathRun codec eval p orders read env cleanup fuel depth

open HayateRustUllbcPathBits (Earlier plain cleared many)
open HayateRustUllbcPathReplies (builtin decl routed actual scalar_return handled)
open HayateRustUllbcPathChanges (Safe)
open HayateRustUllbcCall (resolve respond)
open HayateRustUllbcPathCalls (localCalls)

def Keeps (d : Nat) (mem after : Heap) :=
  ∀ e, e ≠ d → ∀ n, after (.localSlot e) = .bits n → mem (.localSlot e) = .bits n

theorem put (prior : Earlier mem after) (v : Datum) :
    Keeps d mem (replace after (.localSlot d) v) := by
  intro e other n val
  rw [HayateRustUllbcStore.away (fun eq => other (Root.localSlot.inj eq))] at val
  exact prior e n val

def line (j : Nat) (inv : Invocation) :=
  match inv.func with
  | .direct x _ =>
    inv.args.all plain &&
      (builtin inv || ((j == 2 || j == 103 || localCalls.contains j) && x == decl j))
  | _ => false

theorem requirements (ok : line j inv = true) :
    ∃ x name, inv.func = .direct x name ∧ inv.args.all plain = true ∧
      (builtin inv = true ∨ (routed j ∧ x = decl j)) := by
  unfold line at ok
  split at ok
  · rename_i x name eq
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
    refine ⟨x,name,eq,ok.1,ok.2.imp_right ?_⟩
    rintro ⟨case₀,h⟩
    exact ⟨or_assoc.mp case₀,h⟩
  contradiction

theorem moved (ok : line j inv = true) (atSite : inv = site method j)
    (run : prepare mem inv = some (req,after)) :
    Earlier mem after ∧ req.invocation = inv ∧
      (builtin inv = true ∨ (routed j ∧ req = actual j req.values)) := by
  obtain ⟨x,name,fn,normal,loc⟩ := requirements ok
  obtain ⟨kind,_,cur,go,args⟩ := HayateRustUllbcCall.prepared run
  rw [fn,resolve] at go
  obtain ⟨decl₀,rfl⟩ := Prod.mk.inj (Option.some.inj go)
  refine ⟨many normal args,kind,loc.imp_right ?_⟩
  rintro ⟨where₀,rfl⟩
  refine ⟨where₀,?_⟩
  rw [actual,decl₀,← atSite,← kind]

theorem called (ok : line j inv = true) (atSite : inv = site method j)
    (dst : inv.dest.direct = some d)
    (ran : (invoke (atState run₀ method j s) mem inv).map Prod.snd = some post) :
    Keeps d mem post ∧ (builtin inv = true → ∃ n, post (.localSlot d) = .bits n) := by
  obtain ⟨⟨v,result⟩,done,eq⟩ := Option.map_eq_some_iff.mp ran
  change result = post at eq
  subst result
  obtain ⟨req,cur,ans,next,start,got,valid,eff,wrote⟩ := HayateRustUllbcCall.invoked done
  obtain ⟨earlier,kind,loc⟩ := moved ok atSite start
  have safe : Safe ans := by
    rcases loc with here|⟨where₀,actual₀⟩
    · exact (scalar_return here kind got).1
    rw [actual₀] at got
    exact handled where₀ got
  constructor
  · have before := earlier.trans (safe.keeps eff)
    cases e : inv.dest <;> rw [e] at dst <;> try contradiction
    cases dst
    rw [e] at wrote
    change some (replace next (.localSlot d) v) = some post at wrote
    cases wrote
    exact put before v
  intro which
  obtain ⟨n,ret⟩ := (scalar_return which kind got).2
  rw [ret] at valid
  cases valid
  exact ⟨n,(HayateRustUllbcCall.direct done dst).1⟩

theorem during (hit : source method bb.number = some bb)
    (pos : (phases method bb)[k]? = some ph)
    (act₀ : ph.action = .invoke inv) (ok : line bb.number inv = true)
    (dst : inv.dest.direct = some d)
    (ran : tick (atState run₀ method bb.number s) mem ph = some post) :
    Keeps d mem post ∧ (builtin inv = true → ∃ n, post (.localSlot d) = .bits n) := by
  obtain ⟨_,_,term⟩ := HayateRustUllbcLiveSlots.invoked_at pos act₀
  have atSite : inv = site method bb.number := by
    simp only [site,HayateRustUllbcFixedCalls.raw,hit,Option.getD_some,term]
  rw [tick,act₀,act] at ran
  obtain ⟨keep,scalar⟩ := called ok atSite dst ran
  exact ⟨fun e other n val => cleared ph.dead e n (keep e other n val),scalar⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathInvoke
