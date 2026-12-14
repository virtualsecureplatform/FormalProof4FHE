module
public import FormalProof4FHE.HasteBoots.WhirConcreteDomain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPreludeAudit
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

def Returns (w : World) (p : Check A) (a : A) := (run p (shared w)).run.1 = some a

theorem bind {p : Check A} {f : A → Check B} {b : B} :
    Returns w (next p f) b ↔ ∃ a, Returns w p a ∧ Returns w (f a) b := by
  simp only [Returns,next,OracleProgram.run_bind,ObservationReplay.run_bind]
  cases (run p (shared w)).run.1 <;> simp [OracleProgram.run]

theorem pure {a b : A} : Returns w (.pure (some a)) b ↔ a = b :=
  ⟨Option.some.inj,congrArg some⟩

theorem unique {p : Check A} {a b : A} (x : Returns w p a) (y : Returns w p b) : a = b :=
  Option.some.inj (x.symm.trans y)

def require (ok : Prop) : Check Unit := if ok then .pure (some ()) else .pure none

theorem required {ok : Prop} : Returns w (require ok) () ↔ ok := by
  unfold require
  split
  · simp [*,pure]
  · simp [*,Returns,OracleProgram.run]

variable {s br ks : Setup} {index k n m : ℕ} (pr : Digest) (fuel attempts : ℕ)

/-- Replay the table, layer, terminal and delta phases on the same shared
oracle. The program returns the actual values consumed by the branch. -/
def inspect (b : Branch s) (u : Session s) : Check (Inputs s) :=
  next (beginChild pr b.parent) fun t =>
  next (challenges pr fuel attempts _ (rows s.keys) t.input) fun ds =>
  next (execute pr fuel u.wire (ds.1 ++ frame b.top)) fun mid =>
  next (u.terminal mid.1 ds.2 mid.2) fun suffix =>
  next (scalar pr fuel deltaTag (mid.1 ++ suffix)) fun z =>
  .pure (some ⟨b.top,ds.2,mid.2,z.2⟩)

theorem collected {b : Branch s} {u : Session s} {x : Built} {v : Inputs s}
    (h : Trace pr fuel attempts w log b u x v) : Returns w (inspect pr fuel attempts b u) v := by
  obtain ⟨top,tables,layers,delta⟩ := v
  obtain ⟨eq,_,first,mid,suffix,post,hd,hl,hs,hz⟩ := h
  change top = b.top at eq
  subst top
  unfold inspect
  refine bind.mpr ⟨child pr b.parent w,?_,bind.mpr ⟨_,hd.1,bind.mpr ⟨_,hl.1,
    bind.mpr ⟨_,hs.1,bind.mpr ⟨_,hz.1,pure.mpr rfl⟩⟩⟩⟩⟩
  simp only [Returns,beginChild,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure]
  exact WhirDeltaParent.actual _ _ _

variable (d : WhirGkrTerminal.Data s) (msg : WhirTerminalWire.Message d)
    (b : Branch s) (c : Chain s n m)

/-- Equality of arbitrary program-valued layer functions is a specification
check. This construction is internal to the proof. -/
def audit : Check Unit :=
  next (require (b.layers = segment pr fuel (session d msg))) fun _ =>
  next (inspect pr fuel attempts b (session d msg)) fun v =>
  require (v = inputs c)

theorem accepts :
    Returns w (audit pr fuel attempts d msg b c) () ↔
    b.layers = segment pr fuel (session d msg) ∧
    Returns w (inspect pr fuel attempts b (session d msg)) (inputs c) := by
  unfold audit
  rw [bind]
  constructor
  · rintro ⟨⟨⟩,hp,rest⟩
    obtain ⟨v,hv,h⟩ := bind.mp rest
    rw [required.mp h] at hv
    exact ⟨required.mp hp,hv⟩
  · rintro ⟨p,h⟩
    exact ⟨(),required.mpr p,bind.mpr ⟨_,h,required.mpr rfl⟩⟩

theorem aligned {x : Built} (h : Returns w (audit pr fuel attempts d msg b c) ()) :
    Aligned d msg pr fuel attempts w log b x c := by
  obtain ⟨path,values⟩ := (accepts pr fuel attempts d msg b c).mp h
  exact ⟨path,fun _ t => unique (collected pr fuel attempts t) values⟩

theorem agrees {x : Built} (ok : Passed w log (verify s pr fuel attempts b) x) :
    Returns w (audit pr fuel attempts d msg b c) () ↔
    Aligned d msg pr fuel attempts w log b x c := by
  refine ⟨aligned pr fuel attempts d msg b c,fun a => ?_⟩
  obtain ⟨v,t⟩ := WhirGkrLink.recorded pr fuel attempts (session d msg) a.1 ok
  rw [a.2 v t] at t
  exact (accepts pr fuel attempts d msg b c).mpr ⟨a.1,collected pr fuel attempts t⟩

variable (mode : Prelude br ks index k) (job : WhirAuxFork.Parent → Job br ks n m k)

/-- Keep both original branches and the finish program. Only release a
successful result after replay against the job selected by its parent. -/
def checked : Prelude br ks index k where
  initial := mode.initial
  second := mode.second
  finish st l x r y :=
    next (mode.finish st l x r y) fun o =>
    let t := job (parent br ks st l r o)
    next (audit pr fuel attempts t.layout.left.data t.left (branch br st l) t.layout.plan.left) fun _ =>
    next (audit pr fuel attempts t.layout.right.data t.right (branch ks st r) t.layout.plan.right) fun _ =>
    .pure (some o)

theorem finish {st l x r y o} :
    Returns w ((checked pr fuel attempts mode job).finish st l x r y) o ↔
    let t := job (parent br ks st l r o)
    Returns w (mode.finish st l x r y) o ∧
    Returns w (audit pr fuel attempts t.layout.left.data t.left (branch br st l) t.layout.plan.left) () ∧
    Returns w (audit pr fuel attempts t.layout.right.data t.right (branch ks st r) t.layout.plan.right) () := by
  dsimp only [checked]
  constructor
  · intro h
    obtain ⟨a,ha,rest⟩ := bind.mp h
    obtain ⟨⟨⟩,left,rest⟩ := bind.mp rest
    obtain ⟨⟨⟩,right,ret⟩ := bind.mp rest
    obtain rfl := pure.mp ret
    exact ⟨ha,left,right⟩
  · rintro ⟨h,left,right⟩
    exact bind.mpr ⟨_,h,bind.mpr ⟨(),left,bind.mpr ⟨(),right,pure.mpr rfl⟩⟩⟩

theorem linked : Link pr fuel attempts (checked pr fuel attempts mode job) job := by
  intro u _ obs st l x r y o _ _ _ _ h
  obtain ⟨_,left,right⟩ := (finish pr fuel attempts mode job).mp h.1
  exact ⟨aligned _ _ _ _ _ _ _ left,aligned _ _ _ _ _ _ _ right⟩

theorem complete {st l x r y o}
    (link : Link pr fuel attempts (WhirLookupRegistration.plain br ks mode) job)
    (hi : Passed w log mode.initial (st,l))
    (hx : Passed w log (verify br pr fuel attempts (branch br st l)) x)
    (hr : Passed w log (mode.second st l x) r)
    (hy : Passed w log (verify ks pr fuel attempts (branch ks st r)) y)
    (ho : Passed w log (mode.finish st l x r y) o) :
    Returns w ((checked pr fuel attempts mode job).finish st l x r y) o := by
  obtain ⟨left,right⟩ := link w trivial log st l x r y o hi hx hr hy ho
  exact (finish pr fuel attempts mode job).mpr
    ⟨ho.1,(agrees _ _ _ _ _ _ _ hx).mpr left,(agrees _ _ _ _ _ _ _ hy).mpr right⟩

def original := rawBefore pr fuel attempts br ks mode
def guarded := rawBefore pr fuel attempts br ks (checked pr fuel attempts mode job)

theorem preserves (link : Link pr fuel attempts (WhirLookupRegistration.plain br ks mode) job) {a}
    (h : Returns w (original pr fuel attempts mode) a) :
    Returns w (guarded pr fuel attempts mode job) a := by
  have hit : Passed w (run (original pr fuel attempts mode) (shared w)).run.2
      (original pr fuel attempts mode) a := ⟨h,List.Sublist.refl _⟩
  obtain ⟨⟨st,l⟩,hi,rest⟩ := WhirForkExecution.split hit
  obtain ⟨x,hx,rest⟩ := WhirForkExecution.split rest
  obtain ⟨r,hr,rest⟩ := WhirForkExecution.split rest
  obtain ⟨y,hy,rest⟩ := WhirForkExecution.split rest
  obtain ⟨o,ho,ret⟩ := WhirForkExecution.split rest
  obtain rfl := returned ret
  unfold guarded rawBefore
  exact bind.mpr ⟨(st,l),hi.1,bind.mpr ⟨x,hx.1,bind.mpr ⟨r,hr.1,bind.mpr ⟨y,hy.1,
    bind.mpr ⟨o,complete pr fuel attempts mode job link hi hx hr hy ho,pure.mpr rfl⟩⟩⟩⟩⟩

theorem reflects {a} (h : Returns w (guarded pr fuel attempts mode job) a) :
    Returns w (original pr fuel attempts mode) a := by
  unfold guarded rawBefore at h
  obtain ⟨⟨st,l⟩,hi,rest⟩ := bind.mp h
  obtain ⟨x,hx,rest⟩ := bind.mp rest
  obtain ⟨r,hr,rest⟩ := bind.mp rest
  obtain ⟨y,hy,rest⟩ := bind.mp rest
  obtain ⟨o,ho,ret⟩ := bind.mp rest
  unfold original rawBefore
  exact bind.mpr ⟨(st,l),hi,bind.mpr ⟨x,hx,bind.mpr ⟨r,hr,bind.mpr ⟨y,hy,
    bind.mpr ⟨o,((finish pr fuel attempts mode job).mp ho).1,ret⟩⟩⟩⟩⟩

theorem finish_on {st l x r y o a}
    (hi : Passed w log mode.initial (st,l))
    (hx : Passed w log (verify br pr fuel attempts (branch br st l)) x)
    (hr : Passed w log (mode.second st l x) r)
    (hy : Passed w log (verify ks pr fuel attempts (branch ks st r)) y)
    (ho : Passed w log (mode.finish st l x r y) o)
    (h : Returns w (guarded pr fuel attempts mode job) a) :
    Returns w ((checked pr fuel attempts mode job).finish st l x r y) o := by
  unfold guarded rawBefore at h
  obtain ⟨a,ha,rest⟩ := bind.mp h
  have eq : a = (st,l) := unique ha hi.1
  subst a
  obtain ⟨x',hx',rest⟩ := bind.mp rest
  have eq : x' = x := unique hx' hx.1
  subst x'
  obtain ⟨r',hr',rest⟩ := bind.mp rest
  have eq : r' = r := unique hr' hr.1
  subst r'
  obtain ⟨y',hy',rest⟩ := bind.mp rest
  have eq : y' = y := unique hy' hy.1
  subst y'
  obtain ⟨o',ho',_⟩ := bind.mp rest
  obtain ⟨ok,left,right⟩ := (finish pr fuel attempts mode job).mp ho'
  have eq : o' = o := unique ok ho.1
  subst o'
  exact ho'

theorem link_iff : Link pr fuel attempts (WhirLookupRegistration.plain br ks mode) job ↔
    ∀ w a, Returns w (original pr fuel attempts mode) a →
      Returns w (guarded pr fuel attempts mode job) a := by
  refine ⟨fun h _ _ => preserves pr fuel attempts mode job h,?_⟩
  intro allOK u _ obs st l x r y o hi hx hr hy ho
  have hit : Returns u (original pr fuel attempts mode) (parent br ks st l r o,o.body) := by
    unfold original rawBefore
    exact bind.mpr ⟨(st,l),hi.1,bind.mpr ⟨x,hx.1,bind.mpr ⟨r,hr.1,bind.mpr ⟨y,hy.1,
      bind.mpr ⟨o,ho.1,pure.mpr rfl⟩⟩⟩⟩⟩
  have h := allOK u _ hit
  have result := finish_on pr fuel attempts mode job hi hx hr hy ho h
  obtain ⟨_,left,right⟩ := (finish pr fuel attempts mode job).mp result
  exact ⟨aligned _ _ _ _ _ _ _ left,aligned _ _ _ _ _ _ _ right⟩

open ObservationReplay (Agrees)

theorem replay {p : Check A} {a : A} {v : World} (h : Passed w log p a)
    (matchLog : Agrees (shared v) log) : Returns v p a :=
  (congrArg Prod.fst ((OracleProgram.run_replay p).replay (shared w) (shared v)
    (fun o ho => matchLog o (h.2.subset ho)))).trans h.1

/-- Successful replay needs only the observations already present in
the original verifier log, including the child-fork seed. -/
theorem transfer {x : Built} {v : World}
    (ok : Passed w log (verify s pr fuel attempts b) x)
    (matchLog : Agrees (shared v) log)
    (accepted : Returns w (audit pr fuel attempts d msg b c) ()) :
    Returns v (audit pr fuel attempts d msg b c) () := by
  obtain ⟨path,values⟩ := (accepts pr fuel attempts d msg b c).mp accepted
  obtain ⟨a,t⟩ := WhirGkrLink.recorded pr fuel attempts (session d msg) path ok
  have eq := unique (collected pr fuel attempts t) values
  obtain ⟨top,tables,layers,delta⟩ := a
  obtain ⟨et,_,first,mid,suffix,post,hd,hl,hs,hz⟩ := t
  change top = b.top at et
  subst top
  obtain ⟨start,initial,_⟩ := WhirForkExecution.split ok
  have ec : start = child pr b.parent w := by
    have actual : Returns w (beginChild pr b.parent) (child pr b.parent w) := by
      simp only [Returns,beginChild,OracleProgram.run_bind,ObservationReplay.run_bind,
        OracleProgram.run,CanonicalTranscriptSampler.run_pure]
      exact WhirDeltaParent.actual _ _ _
    exact unique initial.1 actual
  subst start
  refine (accepts pr fuel attempts d msg b c).mpr ⟨path,?_⟩
  rw [← eq]
  unfold inspect
  exact bind.mpr ⟨_,replay initial matchLog,bind.mpr ⟨_,replay hd matchLog,
    bind.mpr ⟨_,replay hl matchLog,bind.mpr ⟨_,replay hs matchLog,
      bind.mpr ⟨_,replay hz matchLog,pure.mpr rfl⟩⟩⟩⟩⟩

theorem stable {a} {v : World}
    (hit : Passed w log (original pr fuel attempts mode) a)
    (matchLog : Agrees (shared v) log)
    (pass : Returns w (guarded pr fuel attempts mode job) a) :
    Returns v (guarded pr fuel attempts mode job) a := by
  obtain ⟨⟨st,l⟩,hi,rest⟩ := WhirForkExecution.split hit
  obtain ⟨x,hx,rest⟩ := WhirForkExecution.split rest
  obtain ⟨r,hr,rest⟩ := WhirForkExecution.split rest
  obtain ⟨y,hy,rest⟩ := WhirForkExecution.split rest
  obtain ⟨o,ho,ret⟩ := WhirForkExecution.split rest
  obtain rfl := returned ret
  have result := finish_on pr fuel attempts mode job hi hx hr hy ho pass
  obtain ⟨_,left,right⟩ := (finish pr fuel attempts mode job).mp result
  unfold guarded rawBefore
  refine bind.mpr ⟨(st,l),replay hi matchLog,bind.mpr ⟨x,replay hx matchLog,
    bind.mpr ⟨r,replay hr matchLog,bind.mpr ⟨y,replay hy matchLog,
    bind.mpr ⟨o,?_,pure.mpr rfl⟩⟩⟩⟩⟩
  exact (finish pr fuel attempts mode job).mpr ⟨replay ho matchLog,
    transfer _ _ _ _ _ _ _ hx matchLog left,transfer _ _ _ _ _ _ _ hy matchLog right⟩

end
end FormalProof4FHE.HasteBoots.WhirPreludeAudit
