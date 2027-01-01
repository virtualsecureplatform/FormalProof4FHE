module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWorkerCalls

@[expose] public section
/-! Account for normal exits, error exits and worker calls that reborrow the transcript. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len tag cell transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
theorem terminal_effect (obs : Observed (handler lib fuel depth) i j x mid code current y event)
    (leaves : HayateRustUllbcExit.leave lib.cleanup false current code = some (pc,after))
    (final : (match (generalizing := false) code with | .ret | .abort _ => true | _ => false) = true) :
    pc = none ∧ after = mid := by
  cases obs with
  | localOnly _ _ =>
    cases code <;> try contradiction
    simp only [HayateRustUllbcExit.leave] at leaves
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp leaves
    cases eq
    exact ⟨rfl,rfl⟩
  | invoked => contradiction

theorem final_worker (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (final : finalWorkerBlock i p.number = true) (l : Nat) :
    p.next = none ∧ p.after (.allocation l) = p.mem (.allocation l) := by
  simp only [finalWorkerBlock,valid.hit,Option.any_some,Bool.and_eq_true] at final
  obtain ⟨next,eq⟩ := terminal_effect valid.called valid.leaves final.2
  rw [eq]
  exact ⟨next,(locals_kept valid.localRun final.1).allocations l⟩

theorem Storage.worker_call (safe : Storage lib) (active : worker i)
    (call : usesTranscript i j = true) (prior : Before lib i j origin mem)
    (tr : Transition lib i j mem after)
    (h : HoldsClosure (closureTag i) (workerCell i) transcript tail mem) :
    Saved [1] (workerCell i) mem after := by
  rcases active with rfl | rfl | rfl
  · simp [usesTranscript] at call
    rcases call with rfl | rfl
    · exact safe.accumulator_saves prior tr h
    exact safe.monomial_saves prior tr h
  · simp [usesTranscript] at call
    subst j
    exact safe.known_saves prior tr h
  simp [usesTranscript] at call
  subst j
  exact safe.extract_saves prior tr h

theorem Storage.worker_step (safe : Storage lib) (active : worker i)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (prior : Before lib i p.number origin p.mem)
    (h : HoldsClosure (closureTag i) (workerCell i) transcript tail p.mem) :
    Saved [1] (workerCell i) p.mem p.after ∨
      p.next = none ∧ p.after (.allocation (workerCell i)) = p.mem (.allocation (workerCell i)) := by
  obtain ⟨all,ok,eq⟩ := worker_covered active
  have localCheck := List.all_eq_true.mp all p.code (List.mem_of_find?_eq_some valid.project)
  have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  rw [←num,Bool.or_eq_true,Bool.or_eq_true] at localCheck
  have tr : Transition lib i p.number p.mem p.after := ⟨_,_,_,valid,rfl,rfl,rfl⟩
  rcases localCheck with (call|plain)|final
  · exact .inl (safe.worker_call active call prior tr h)
  · have held := safe.step ok tr plain
    rw [eq] at held
    exact .inl (.of_shield _ held)
  exact .inr (final_worker valid final _)

theorem Storage.worker_body (safe : Storage lib) (active : worker i)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (seen : ∀ q ∈ ps, Before lib i q.number origin q.mem)
    (h : HoldsClosure (closureTag i) (workerCell i) transcript tail mem) :
    post (.allocation (workerCell i)) = captured (closureTag i) transcript tail := by
  induction run with
  | done => exact h.fields
  | @cons p ps valid rest ih =>
    rcases safe.worker_step active valid (seen _ List.mem_cons_self) h with live | ⟨last,held⟩
    · exact ih (fun q used => seen q (List.mem_cons_of_mem _ used)) (h.forward live)
    rw [last] at rest
    cases rest
    exact held.trans h.fields

theorem Storage.worker_preserves (safe : Storage lib) (active : worker i)
    (frame : Frame lib fuel depth i x mem xs post ans y)
    (h : HoldsClosure (closureTag i) (workerCell i) transcript tail (enter i mem xs)) :
    post (.allocation (workerCell i)) = captured (closureTag i) transcript tail := by
  obtain ⟨ps,run,_⟩ := frame.trace
  refine safe.worker_body active run (origin := enter i mem xs) ?_ h
  intro q seen
  have here : Occurs ps q.number q := ⟨seen,rfl⟩
  exact here.prefix_run run

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
