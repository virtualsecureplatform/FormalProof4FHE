module
public import FormalProof4FHE.HasteBoots.WhirTerminalMachine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPreludeTrace
open InputIndexedOracle NativeTranscript OracleProgram
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirForkExecution (Check Passed next split)
open WhirLookupRegistration (Setup Prelude verify Branch branch parent rawBefore Start Packet Finish)
open WhirTerminalMachine (Job)
open WhirDeltaExecution (Built beginChild)
open WhirDeltaParent (child)
open WhirTerminalWire (Logged)
open ObservationReplay (Agrees)
noncomputable section

variable {A B : Type} {w v : World} {log more : List Observation} {p : Check A} {a : A}

def events (w : World) (p : Check A) := (run p (shared w)).run.2

theorem pass (h : Passed w log p a) (matchLog : Agrees (shared v) log) :
    Passed v log p a := by
  have eq := (run_replay p).replay (shared w) (shared v)
    (fun o ho => matchLog o (h.2.subset ho))
  unfold Passed
  rw [eq]
  exact h

theorem own (h : Passed w log p a) : Passed w (events w p) p a :=
  ⟨h.1,List.Sublist.refl _⟩

theorem extend (h : Passed w log p a) (sub : log.Sublist more) : Passed w more p a :=
  ⟨h.1,h.2.trans sub⟩

variable {s br ks : Setup} {n m k index : ℕ} {pr : Digest} {fuel attempts : ℕ}
    {d : WhirGkrTerminal.Data s} {msg : WhirTerminalWire.Message d}
    {b : Branch s} {x : Built} {c : WhirGkrLayout.Chain s n m}

theorem include_log (h : Logged d msg pr fuel attempts w log b x c) (sub : log.Sublist more) :
    Logged d msg pr fuel attempts w more b x c := by
  obtain ⟨top,reg,first,mid,suffix,post,hd,hl,hs,hz⟩ := h
  exact ⟨top,reg,first,mid,suffix,post,extend hd sub,extend hl sub,extend hs sub,extend hz sub⟩

theorem began (ok : Passed w log (verify s pr fuel attempts b) x) :
    Passed w log (beginChild pr b.parent) (child pr b.parent w) := by
  obtain ⟨_,h,_⟩ := split ok
  refine ⟨?_,h.2⟩
  simp only [beginChild,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure]
  exact WhirDeltaParent.actual _ _ _

theorem transfer (ok : Passed w log (verify s pr fuel attempts b) x)
    (h : Logged d msg pr fuel attempts w log b x c) (matchLog : Agrees (shared v) log) :
    Logged d msg pr fuel attempts v log b x c := by
  have same := Option.some.inj ((pass (began ok) matchLog).1.symm.trans
    (began (pass ok matchLog)).1)
  obtain ⟨top,reg,first,mid,suffix,post,hd,hl,hs,hz⟩ := h
  rw [same] at hd
  exact ⟨top,reg,first,mid,suffix,post,pass hd matchLog,pass hl matchLog,
    pass hs matchLog,pass hz matchLog⟩

variable (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (job : WhirAuxFork.Parent → Job br ks n m k)

/-- The required GKR and delta observations must occur inside the
respective branch. Calls on other inputs are unconstrained. -/
def Good (w : World) :=
  let log := events w (rawBefore pr fuel attempts br ks mode)
  ∀ st l x r y o,
    Passed w log mode.initial (st,l) →
    Passed w log (verify br pr fuel attempts (branch br st l)) x →
    Passed w log (mode.second st l x) r →
    Passed w log (verify ks pr fuel attempts (branch ks st r)) y →
    Passed w log (mode.finish st l x r y) o →
    let t := job (parent br ks st l r o)
    Logged t.layout.left.data t.left pr fuel attempts w
      (events w (verify br pr fuel attempts (branch br st l))) (branch br st l) x t.layout.plan.left ∧
    Logged t.layout.right.data t.right pr fuel attempts w
      (events w (verify ks pr fuel attempts (branch ks st r))) (branch ks st r) y t.layout.plan.right

theorem change_world (good : Good pr fuel attempts mode job w)
    (agree : Agrees (shared v) (events w (rawBefore pr fuel attempts br ks mode))) :
    Good pr fuel attempts mode job v := by
  let p := rawBefore pr fuel attempts br ks mode
  have same : events v p = events w p :=
    congrArg Prod.snd ((run_replay p).replay (shared w) (shared v) agree)
  have back : Agrees (shared w) (events w p) := (run_replay p).truthful _
  unfold Good
  rw [same]
  intro log st l x r y o hi hx hr hy ho
  have ix := pass hx back
  have iy := pass hy back
  obtain ⟨left,right⟩ := good st l x r y o (pass hi back) ix (pass hr back) iy (pass ho back)
  have go {s : Setup} {b : Branch s} {a : Built} {d : WhirGkrTerminal.Data s}
      {msg : WhirTerminalWire.Message d} {c : WhirGkrLayout.Chain s n m}
      (h : Passed w log (verify s pr fuel attempts b) a)
      (trace : Logged d msg pr fuel attempts w (events w (verify s pr fuel attempts b)) b a c) :
      Logged d msg pr fuel attempts v (events v (verify s pr fuel attempts b)) b a c := by
    have sub : Agrees (shared v) (events w (verify s pr fuel attempts b)) :=
      fun z hz => agree z (h.2.subset hz)
    have eq : events v (verify s pr fuel attempts b) = events w (verify s pr fuel attempts b) :=
      congrArg Prod.snd ((run_replay _).replay (shared w) (shared v) sub)
    rw [eq]
    exact transfer (own h) trace sub
  exact ⟨go ix left,go iy right⟩

theorem apply_good (good : Good pr fuel attempts mode job w)
    {st l x r y o}
    (hi : Passed w log mode.initial (st,l))
    (hx : Passed w log (verify br pr fuel attempts (branch br st l)) x)
    (hr : Passed w log (mode.second st l x) r)
    (hy : Passed w log (verify ks pr fuel attempts (branch ks st r)) y)
    (ho : Passed w log (mode.finish st l x r y) o) :
    let t := job (parent br ks st l r o)
    Logged t.layout.left.data t.left pr fuel attempts w log (branch br st l) x t.layout.plan.left ∧
    Logged t.layout.right.data t.right pr fuel attempts w log (branch ks st r) y t.layout.plan.right := by
  let p := rawBefore pr fuel attempts br ks mode
  have run : Passed w (events w p) p (parent br ks st l r o,o.body) := by
    refine ⟨?_,List.Sublist.refl _⟩
    simp only [p,rawBefore,next,OracleProgram.run_bind,ObservationReplay.run_bind,
      hi.1,hx.1,hr.1,hy.1,ho.1]
    rfl
  obtain ⟨a,ha,rest⟩ := split run
  obtain rfl := Option.some.inj (ha.1.symm.trans hi.1)
  obtain ⟨x',hx',rest⟩ := split rest
  obtain rfl := Option.some.inj (hx'.1.symm.trans hx.1)
  obtain ⟨r',hr',rest⟩ := split rest
  obtain rfl := Option.some.inj (hr'.1.symm.trans hr.1)
  obtain ⟨y',hy',rest⟩ := split rest
  obtain rfl := Option.some.inj (hy'.1.symm.trans hy.1)
  obtain ⟨o',ho',_⟩ := split rest
  obtain rfl := Option.some.inj (ho'.1.symm.trans ho.1)
  obtain ⟨left,right⟩ := good _ _ _ _ _ _ ha hx' hr' hy' ho'
  exact ⟨include_log left hx.2,include_log right hy.2⟩

theorem of_link (h : WhirTerminalMachine.Link pr fuel attempts mode job)
    (allowed : WhirLookupRegistration.Allowed pr fuel attempts br ks mode w) :
    Good pr fuel attempts mode job w := by
  unfold Good
  intro log st l x r y o hi hx hr hy ho
  obtain ⟨left,right⟩ := h w allowed log st l x r y o hi hx hr hy ho
  have localize {s : Setup} {b : Branch s} {a : Built} {d : WhirGkrTerminal.Data s}
      {msg : WhirTerminalWire.Message d} {c : WhirGkrLayout.Chain s n m}
      (ok : Passed w log (verify s pr fuel attempts b) a)
      (aligned : WhirTerminalWire.Aligned d msg pr fuel attempts w log b a c) :
      Logged d msg pr fuel attempts w (events w (verify s pr fuel attempts b)) b a c := by
    refine WhirTerminalWire.logged _ _ _ _ _ _ _ _ _ _ ?_ (own ok)
    refine ⟨aligned.1,fun v h => aligned.2 v ?_⟩
    obtain ⟨top,reg,first,mid,suffix,post,hd,hl,hs,hz⟩ := h
    exact ⟨top,reg,first,mid,suffix,post,extend hd ok.2,extend hl ok.2,
      extend hs ok.2,extend hz ok.2⟩
  exact ⟨localize hx left,localize hy right⟩

end
end FormalProof4FHE.HasteBoots.WhirPreludeTrace
