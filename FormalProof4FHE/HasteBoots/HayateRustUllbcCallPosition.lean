module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackReturn

@[expose] public section
/-!
# Identify the call terminator and the last local instruction from a phase position
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCallPosition

open HayateRustSource (sourceBody count siteHooks releaseLayout)
open HayateRustUllbcHeap (Heap Datum Address)
open HayateRustUllbcCall (Request Service)
open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcPhases (Phase Action invocation phases instructions ending localStep)
open HayateRustUllbcProjection (callee terminator statements regular Hook)
open HayateRustUllbcSchedule (schedule clear)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcCallSites (primary)
open HayateRustWordFlow (calls)
open HayateRustMir (Callee Instruction Statement SiteRef Poll)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {p : Phase} {op : Instruction} {inv : Invocation} {f : Callee}
    {i d j k u : Nat} {bb : BasicBlock} {ds : List Nat} {ref : SiteRef}
    {lib : Service} {mem after : Heap} {how : Poll} {job : Option SiteRef}
/-- The first operation for a call terminator can be a visit,
    an unwrap inspection or an invocation with a poll. -/
inductive Head (p : Phase) : Instruction → Invocation → Prop
  | inspect {ref : SiteRef} {inv : Invocation} (act : p.action = .inspect inv) :
      Head p (.visit ref) inv
  | unwrap {d : Nat} {inv : Invocation} (act : p.action = .inspect inv) :
      Head p (.unwrap d) inv
  | invoke {ref : SiteRef} {inv : Invocation} {d : Nat} {how : Poll} {job : Option SiteRef}
      (act : p.action = .invoke inv) : Head p (.invoke ref d how job) inv

theorem at_invocation {x : Invocation}
    (ph : (invocation ds x f)[k]? = some p) (pos : (f.interpret d)[k]? = some op)
    (seen : Head p op inv) :
    k = 0 ∧ x = inv ∧ p.dead = ds ∧ (f.interpret d)[0]? = some op := by
  cases k with
  | zero =>
    refine ⟨rfl,?_,?_,pos⟩
    · cases f <;> cases ph <;> cases seen <;> rename_i h <;> cases h <;> rfl
    · cases f <;> cases ph <;> rfl
  | succ k =>
    cases k <;> cases f <;> first | contradiction | cases pos; cases seen

theorem last (ph : (ending i bb ds)[k]? = some p)
    (pos : (calls (terminator releaseLayout (siteHooks i bb.number) bb.exit))[k]? = some op)
    (seen : Head p op inv) :
    k = 0 ∧ p.dead = ds ∧ ∃ j u, bb.exit = .call inv j u ∧
      ((callee releaseLayout (siteHooks i bb.number) inv).interpret
        (inv.dest.base.getD 0))[0]? = some op := by
  unfold ending at ph
  dsimp only at ph
  cases e : bb.exit <;> rw [e] at ph pos <;> try contradiction
  case ret =>
    cases h : siteHooks i bb.number <;> rw [h] at ph <;> try contradiction
    cases k with
    | zero => cases ph; cases seen <;> contradiction
    | succ => contradiction
  case call x j u =>
    obtain ⟨rfl,rfl,dead,first⟩ := at_invocation ph pos seen
    exact ⟨rfl,dead,j,u,rfl,first⟩

theorem located (ph : (phases i bb)[k]? = some p) (pos : (instructions i bb)[k]? = some op)
    (seen : Head p op inv) :
    k = (schedule bb.body).groups.length ∧ p.dead = (schedule bb.body).finalDead ∧
    ∃ j u, bb.exit = .call inv j u ∧
      ((callee releaseLayout (siteHooks i bb.number) inv).interpret
        (inv.dest.base.getD 0))[0]? = some op := by
  let gs := (schedule bb.body).groups.map localStep
  let sts := (statements releaseLayout (siteHooks i bb.number) bb.body).map Statement.interpret
  have eq : sts.length = gs.length := by
    have h := congrArg List.length
      (HayateRustUllbcOperations.slots releaseLayout (siteHooks i bb.number) bb.body)
    rw [List.length_map,List.length_map] at h
    simp only [sts,gs,List.length_map,HayateRustUllbcSchedule.length]
    exact h
  simp only [phases] at ph
  simp only [instructions] at pos
  rcases Nat.lt_or_ge k gs.length with lt | ge
  · rw [List.getElem?_append_left lt,List.getElem?_map] at ph
    obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp ph
    cases seen <;> contradiction
  · rw [List.getElem?_append_right ge] at ph
    rw [List.getElem?_append_right (show sts.length ≤ k by omega),eq] at pos
    obtain ⟨z,rest⟩ := last ph pos seen
    have n : k = gs.length := by omega
    simp only [gs,List.length_map] at n
    exact ⟨n,rest⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCallPosition
