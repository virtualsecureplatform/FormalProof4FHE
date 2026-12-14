module
public import FormalProof4FHE.HasteBoots.WhirPreludeCases

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPreludeReplay
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirLookupRegistration (Setup Prelude branch parent verify Branch rawBefore)
open WhirGkrLink (Session Trace inputs segment Inputs)
open WhirForkExecution (Check next Passed returned scalar)
open WhirTerminalMachine (Job Link)
open WhirTerminalWire (Aligned session)
open WhirDeltaExecution (Built beginChild)
open WhirDeltaParent (child deltaTag)
open WhirGkrExecution (execute)
open WhirLookupRetry (challenges)
open WhirLookupLayout (rows)
open WhirLookupTop (frame)
open WhirGkrLayout (Chain)
open OracleProgram (run)
open scoped Classical
noncomputable section

variable {A B : Type} {w : World} {log : List Observation}

open WhirPreludeAudit (Returns checked original guarded require audit inspect)
open WhirOrderedSchedule (events)

theorem append {p : Check A} {a : A} (h : Returns w p a) (f : A → Check B) :
    events w (next p f) = events w p ++ events w (f a) := by
  unfold Returns at h
  simp only [events,next,OracleProgram.run_bind,ObservationReplay.run_bind,h]

theorem silent (a : Option A) : events w (.pure a) = [] := rfl

variable {s br ks : Setup} {index k n m : ℕ} (pr : Digest) (fuel attempts : ℕ)

/-- A successful branch replays exactly its original sequence of calls,
including all retries and the same delta prefix. -/
theorem inspection {b : Branch s} {u : Session s} {x : Built}
    (path : b.layers = segment pr fuel u)
    (ok : Returns w (verify s pr fuel attempts b) x) :
    events w (inspect pr fuel attempts b u) = events w (verify s pr fuel attempts b) := by
  have hit : Passed w (events w (verify s pr fuel attempts b)) (verify s pr fuel attempts b) x :=
    ⟨ok,List.Sublist.refl _⟩
  obtain ⟨t,ht,rest⟩ := WhirForkExecution.split hit
  obtain ⟨⟨first,ds⟩,hd,rest⟩ := WhirForkExecution.split rest
  obtain ⟨tail,hr,rest⟩ := WhirForkExecution.split rest
  rw [path] at hr
  obtain ⟨⟨mid,ls⟩,hl,endLayer⟩ := WhirForkExecution.split hr
  obtain ⟨suffix,hs,endLayer⟩ := WhirForkExecution.split endLayer
  obtain ⟨z,hz,rest⟩ := WhirForkExecution.split rest
  obtain ⟨weights,hw,_⟩ := WhirForkExecution.split rest
  have sub := (WhirGkrExecution.executed pr fuel u.wire hl).1
  have joined : first ++ (frame b.top ++ tail) = mid ++ suffix := by
    have take := List.prefix_iff_eq_take.mp sub
    have back : (first ++ frame b.top) ++ mid.drop (first ++ frame b.top).length = mid :=
      (congrArg (· ++ mid.drop (first ++ frame b.top).length) take).trans (List.take_append_drop _ _)
    rw [← returned endLayer,← List.append_assoc,← List.append_assoc,back]
  have ht' : Returns w _ t := ht.1
  have hd' : Returns w _ (first,ds) := hd.1
  have hr' : Returns w _ tail := hr.1
  have hl' : Returns w _ (mid,ls) := hl.1
  have hs' : Returns w _ suffix := hs.1
  have hz' : Returns w _ z := hz.1
  have hw' : Returns w _ weights := hw.1
  have same : events w (segment pr fuel u (first ++ frame b.top) ds) =
      events w (execute pr fuel u.wire (first ++ frame b.top)) ++
        events w (u.terminal mid ds ls) := by
    simp only [WhirGkrLink.segment,append hl',append hs',silent,List.append_nil]
  unfold inspect verify
  simp only [path,append ht',append hd',append hr',append hl',append hs',append hz',append hw',
    silent,List.append_nil,same,List.append_assoc]
  change Returns w (scalar pr fuel deltaTag (first ++ (frame b.top ++ tail))) z at hz'
  rw [joined] at hz' ⊢
  simp only [append hz',silent,List.append_nil]

theorem same {x : Built} {d : WhirGkrTerminal.Data s} {msg : WhirTerminalWire.Message d}
    {b : Branch s} {c : Chain s n m}
    (ok : Returns w (verify s pr fuel attempts b) x)
    (passed : Returns w (audit pr fuel attempts d msg b c) ()) :
    events w (audit pr fuel attempts d msg b c) = events w (verify s pr fuel attempts b) := by
  obtain ⟨path,hit⟩ := (WhirPreludeAudit.accepts pr fuel attempts d msg b c).mp passed
  have first := (WhirPreludeAudit.required (w := w)).mpr path
  rw [audit,append first,append hit,inspection pr fuel attempts path ok]
  simp [require,path,silent]

variable (mode : Prelude br ks index k) (job : WhirAuxFork.Parent → Job br ks n m k)

/-- On acceptance the two replays form a sublist of the original
history, appended in order after the successful finish. -/
theorem overhead {a} (h : Returns w (guarded pr fuel attempts mode job) a) :
    let l := events w (original pr fuel attempts mode)
    ∃ extra, extra.Sublist l ∧ events w (guarded pr fuel attempts mode job) = l ++ extra := by
  obtain ⟨⟨st,l⟩,hi,rest⟩ := WhirPreludeAudit.bind.mp h
  obtain ⟨x,hx,rest⟩ := WhirPreludeAudit.bind.mp rest
  obtain ⟨r,hr,rest⟩ := WhirPreludeAudit.bind.mp rest
  obtain ⟨y,hy,rest⟩ := WhirPreludeAudit.bind.mp rest
  obtain ⟨o,ho,_⟩ := WhirPreludeAudit.bind.mp rest
  obtain ⟨hf,left,right⟩ := (WhirPreludeAudit.finish pr fuel attempts mode job).mp ho
  change Returns w mode.initial (st,l) at hi
  change Returns w (mode.second st l x) r at hr
  have a1 := same pr fuel attempts hx left
  have a2 := same pr fuel attempts hy right
  let ls := events w (verify br pr fuel attempts (branch br st l))
  let rs := events w (verify ks pr fuel attempts (branch ks st r))
  refine ⟨ls ++ rs,?_,?_⟩
  · simp only [original,rawBefore,append hi,append hx,append hr,append hy,append hf,silent,List.append_nil]
    exact (List.Sublist.append (List.Sublist.refl ls)
      (((List.sublist_append_left rs _).trans (List.sublist_append_right _ _)))).trans
        (List.sublist_append_right _ _)
  · simp only [checked] at ho
    simp only [guarded,original,rawBefore,checked,append ho,append hi,append hx,append hr,append hy,append hf,
      append left,append right,a1,a2,silent,List.append_nil,List.append_assoc,ls,rs]

theorem budget {a} (h : Returns w (guarded pr fuel attempts mode job) a) :
    (events w (guarded pr fuel attempts mode job)).length ≤
      2 * (events w (original pr fuel attempts mode)).length := by
  obtain ⟨extra,sub,eq⟩ := overhead pr fuel attempts mode job h
  rw [eq,List.length_append,two_mul]
  exact Nat.add_le_add_left sub.length_le _

theorem footprint {a} (h : Returns w (guarded pr fuel attempts mode job) a) :
    ObservationReplay.footprint ((events w (guarded pr fuel attempts mode job)).map WhirSharedMachine.view) =
    ObservationReplay.footprint ((events w (original pr fuel attempts mode)).map WhirSharedMachine.view) := by
  obtain ⟨extra,sub,eq⟩ := overhead pr fuel attempts mode job h
  rw [eq,List.map_append,ObservationReplay.footprint,ObservationReplay.footprint,List.toFinset_append,
    Finset.union_eq_left.mpr]
  intro o ho
  exact List.mem_toFinset.mpr ((sub.map _).subset (List.mem_toFinset.mp ho))

/-- Retain a program's oracle transcript internally and compute a new
return value from that transcript, without issuing another call. -/
def observe (p : OracleProgram.Program A) (f : List Observation → B) :=
  WhirLookupRegistration.monitor p (fun l _ => f l)

theorem observed (p : OracleProgram.Program A) (u : World) (f : List Observation → B) :
    (run (observe p f) u).run = (f (run p u).run.2,(run p u).run.2) :=
  WhirLookupRegistration.monitored p u (fun l _ => f l)

/-- Evaluate the proof-side audit locally using only recorded bytes. -/
def localCheck :=
  observe (original pr fuel attempts mode) fun l =>
    (run (guarded pr fuel attempts mode job) (shared (WhirPreludeCases.tape l))).run.1

theorem local_result (u : World) :
    (run (localCheck pr fuel attempts mode job) (shared u)).run =
      ((run (guarded pr fuel attempts mode job) (shared u)).run.1,
        events u (original pr fuel attempts mode)) := by
  rw [localCheck,observed]
  let p := original pr fuel attempts mode
  let q := guarded pr fuel attempts mode job
  let l := events u p
  let v := WhirPreludeCases.tape l
  have truth : ObservationReplay.Agrees (shared u) l :=
    (OracleProgram.run_replay p).truthful (shared u)
  have hv : ObservationReplay.Agrees (shared v) l := WhirPreludeCases.truthful truth
  have eq : (run p (shared v)).run = (run p (shared u)).run :=
    (OracleProgram.run_replay p).replay _ _ hv
  have both (a) : Returns v q a ↔ Returns u q a := by
    constructor
    · intro h
      have origin := WhirPreludeAudit.reflects pr fuel attempts mode job h
      exact WhirPreludeAudit.stable pr fuel attempts mode job
        (w := v) (log := l) ⟨origin,by rw [eq]; exact List.Sublist.refl _⟩ truth h
    · intro h
      have origin := WhirPreludeAudit.reflects pr fuel attempts mode job h
      exact WhirPreludeAudit.stable pr fuel attempts mode job
        (w := u) (log := l) ⟨origin,List.Sublist.refl _⟩ hv h
  refine Prod.ext ?_ rfl
  change (run q (shared v)).run.1 = (run q (shared u)).run.1
  cases res : (run q (shared u)).run.1 with
  | some a => exact (both a).mpr res
  | none =>
    cases other : (run q (shared v)).run.1 with
    | none => rfl
    | some a =>
      have impossible : none = some a := res.symm.trans ((both a).mp other)
      contradiction

theorem unchanged : WhirPreludeCases.Certificate pr fuel attempts mode job ↔
    ∀ u, (run (localCheck pr fuel attempts mode job) (shared u)).run =
      (run (original pr fuel attempts mode) (shared u)).run := by
  rw [WhirPreludeCases.exact_link,WhirPreludeAudit.link_iff]
  constructor
  · intro h u
    rw [local_result]
    refine Prod.ext ?_ rfl
    let p := original pr fuel attempts mode
    let q := guarded pr fuel attempts mode job
    change (run q (shared u)).run.1 = (run p (shared u)).run.1
    cases res : (run p (shared u)).run.1 with
    | some a => exact h u a res
    | none =>
      cases other : (run q (shared u)).run.1 with
      | none => rfl
      | some a =>
        have impossible : none = some a :=
          res.symm.trans (WhirPreludeAudit.reflects pr fuel attempts mode job other)
        contradiction
  · intro all u a h
    have eq := all u
    rw [local_result] at eq
    exact (congrArg Prod.fst eq).trans h

end
end FormalProof4FHE.HasteBoots.WhirPreludeReplay
