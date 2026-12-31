module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathDepart

@[expose] public section
/-!
# Transport the Merkle register invariant across every instruction and exit
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathLive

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

open HayateRustUllbcPathSites (start need finish subset tested Kind kind resultOK putOK
  callOK readFrom recorded fromLength parent marker siteOK sites exitOK active valid)
open HayateRustUllbcPathScalar (Matches)
open HayateRustMir (Instruction Rhs SiteRef Register)
variable {o : Rhs} {instr : Instruction} {ref : SiteRef} {reg : Register}

open HayateRustUllbcPathBits (Earlier cleared)
open HayateRustUllbcPathInvoke (Keeps)
open HayateRustUllbcPathPositions (at_put at_visit gone checked on)
open HayateRustUllbcPathReflect (Reflects)
open HayateRustUllbcPathDepart (guards preserved)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustWordEval (eval)
open HayateRustTagOrigins (Origin update)
open HayateRustUllbcCapture (collect)
open HayateRustCalls (Call)
open HayateRustMir (set)
variable {α : Type} {a : Call α} {orig : Origin} {xs ys : List Nat} {tag val : Nat}
    {last : Heap} {log : List HayateRustUllbcCapture.Write}

def Live (a : Call α) (xs : List Nat) (mem : Heap) (orig : Origin) (reg : Register) :=
  Matches xs mem (HayateRustWordEval.raw a orig reg) ∧
    ∀ d ∈ xs, tested d = true → HayateRustWordEval.raw a orig reg d = reg d

theorem Live.mono (ok : Live a xs mem orig reg) (sub : ∀ d ∈ ys, d ∈ xs) :
    Live a ys mem orig reg :=
  ⟨fun d hd => ok.1 d (sub d hd),fun d hd => ok.2 d (sub d hd)⟩

def value (r : Register) (n : Nat) : Kind → Nat
  | .input => n
  | .compute e => eval r e
  | .copy e => r e
  | .empty | .gone => 0

def origin (orig : Origin) (d : Nat) (o : Rhs) :=
  update (fun _ => .separate) orig (.put d o)

theorem elsewhere (a : Call α) (orig : Origin) (reg : Register) (o : Rhs)
    (d n : Nat) (diff : i ≠ d) :
    HayateRustWordEval.raw a (origin orig d o) (set reg d n) i =
      HayateRustWordEval.raw a orig reg i := by
  simp only [HayateRustWordEval.raw,HayateRustTagOrigins.replace,origin,update,
    HayateRustTagOrigins.write,HayateRustMir.set,ite_eq_right diff]

theorem Live.put (live : Live a (need bb k) mem orig reg)
    (where₀ : siteOK bb k ph (.put d o) = true)
    (keep : Keeps d mem post)
    (reflect : Reflects (HayateRustWordEval.raw a orig reg) post d (kind bb k d o))
    (input : kind bb k d o = .input → post (.localSlot d) = .bits val)
    (written : d ∈ need bb (k+1) →
      HayateRustWordEval.raw a (origin orig d o) (set reg d tag) d =
        value (HayateRustWordEval.raw a orig reg) val (kind bb k d o)) :
    Live a (need bb (k+1)) post (origin orig d o) (set reg d tag) := by
  obtain ⟨sub,_,shape⟩ := at_put where₀
  constructor
  · intro e he n bit
    by_cases same : e = d
    · subst e
      rw [written he]
      generalize cat : kind bb k d o = mode at reflect ⊢
      cases mode with
      | gone => exact (gone cat he).elim
      | input => exact Datum.bits.inj ((input cat).symm.trans bit)
      | empty | compute => exact Datum.bits.inj (Eq.trans (Eq.symm reflect) bit)
      | copy => exact reflect n bit
    rw [elsewhere _ _ _ _ _ _ same]
    exact live.1 e (sub e he same) n (keep e same n bit)
  intro e he test
  by_cases same : e = d
  · subst e
    rcases shape with rfl | ⟨_,rfl,off⟩
    · simp only [HayateRustWordEval.raw,HayateRustTagOrigins.replace,origin,update,
        HayateRustTagOrigins.write,HayateRustTagOrigins.source,ite_true,Option.map_none,
        Option.getD_none]
    rw [off] at test
    contradiction
  rw [elsewhere _ _ _ _ _ _ same,HayateRustMir.set,ite_eq_right same]
  exact live.2 e (sub e he same) test

theorem Live.visit (live : Live a (need bb k) mem orig reg)
    (where₀ : siteOK bb k ph (.visit ref) = true) (ran : tick svc mem ph = some post) :
    Live a (need bb (k+1)) post orig reg := by
  obtain ⟨sub,visit⟩ := at_visit where₀
  have prior : Earlier mem post := by
    rcases visit with ⟨_,_,_,_,e⟩|⟨_,_,_,e⟩ <;> rw [tick,e,act] at ran <;>
      cases ran <;> exact cleared _
  exact ⟨(live.mono sub).1.earlier prior,(live.mono sub).2⟩

theorem Live.enter (live : Live a (start (some bb.number)) mem orig reg)
    (hit : source method bb.number = some bb) (facts : Facts bb.number mem out) :
    Live a (need bb 0) mem orig reg :=
  live.mono (checked hit (on facts)).2.1

theorem Live.branch (live : Live a (finish bb) last orig reg)
    (hit : source method bb.number = some bb) (facts : Facts bb.number mem out) :
    Agrees method (beforeExit method bb last) reg reg bb.exit :=
  guards (checked hit (on facts)).2.2.1 live.1 live.2

theorem Live.next (live : Live a (finish bb) last orig reg)
    (hit : source method bb.number = some bb) (facts : Facts bb.number mem out)
    (run : collect svc (phases method bb) mem = some (log,last))
    (go : leave cleanup (HayateRustUllbcExit.checked method) (beforeExit method bb last)
      bb.exit = some (pc,out)) : Live a (start pc) out orig reg := by
  have sub := (checked hit (on facts)).2.2.2.1 pc (HayateRustUllbcLength.destination go)
  refine ⟨?_,(live.mono sub).2⟩
  intro d used n stored
  exact live.1 d (sub d used) n (preserved hit facts run go (sub d used) stored)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathLive
