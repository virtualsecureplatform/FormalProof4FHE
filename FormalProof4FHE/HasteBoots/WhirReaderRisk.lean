module
public import FormalProof4FHE.HasteBoots.WhirFiniteExecution

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirReaderRisk
open WhirGoldFour (K)
open WhirMultiProof (Cache)
open WhirActiveSchedule (Inputs readers)
open WhirHistorySchedule (schedule)
open WhirProofLoop (after)
open WhirProofRounds (key)
open WhirContinuation (Trace)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open WhirDecodedReader (Extension)
open scoped Classical
noncomputable section
open MeasureTheory
open WhirMerkleCache (cache)
open WhirDynamicSchedule (build)
open WhirSharedMachine (shared)
open WhirLiftFreeze (Source cost Result)
open WhirLookupRegistration (Setup)
variable {br ks : Setup} {n m k gl gr rl rr h t b f : ℕ}
open WhirLiftTerminal (Stage jobs Sound)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (Link design Seen)
open WhirGkrLink (Checked)
open WhirGkrCircuit (registered Verified)
open WhirGkrTerminal (Valid)
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkExecution (Check split)
open WhirMultiplicity (prepare publicData circuit)
open WhirForkVerifier (Machine Wire Output pipeline stage inst)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirDeltaGroups (Separated)


open WhirRepresentative (Geometry empty setup run program final Accepted Reached step
  first second third Timing fixed independent)
open WhirMerkleCache (past stable)

structure Readers where
  initial : Input → Cache
  first : Input → Cache
  second : Input → Cache
  third : Input → Cache

instance : Nonempty Readers :=
  ⟨⟨fun _ _ => none,fun _ _ => none,fun _ _ => none,fun _ _ => none⟩⟩

variable {g : ℕ} (z : Geometry g) (pr : Digest) [NeZero k] (pub : Public n m k)
    (q fuel : ℕ) (init : Check (Parent × Wire k))

def install (r : Readers) : Inputs g :=
  ⟨z.w,z.half,z.grind,r.initial,r.first,r.second,r.third⟩

def Initial (r : Readers) (c : Cache) (a : Parent) (p : Wire k) (o : Output k) :=
  let i := inst pub a p (stage pub a p o.batch o.lin o.fold) o.beta
  let f := r.initial o.preEta
  WhirForkCache.select pr o.preEta f = WhirForkCache.select pr o.preEta c ∧
  WhirSharedPath.sourceWord i c o.eta = WhirSharedPath.sourceWord i f o.eta

def Points (r : Readers) (c : Cache) (p : Wire k) (o : Output k) (tr : Trace) :=
  Extension pub.ctx 1 c (r.first (first p o tr)) p.proof.initial.msg.nextRoot 13 3 ∧
  Extension pub.ctx 2 c (r.second (second p o tr)) p.proof.second.msg.nextRoot 12 3 ∧
  Extension pub.ctx 3 c (r.third (third p o tr)) p.proof.third.msg.nextRoot 13 1

def late := {w | ∃ a p o tr, Reached z pr pub q fuel init w a p o tr ∧
    ¬ Timing z pr pub q fuel init w p o tr}

def miss (r : Readers) := {w |
  let c := final z pr pub q fuel init w
  ∃ a p o tr, Reached z pr pub q fuel init w a p o tr ∧
    ¬ (Initial pr pub r c a p o ∧ Points pub r c p o tr)}

def packet (w : World) :=
  (past (step k) (program pr pub q fuel init (empty z)) q w).run

theorem replay {u v : World} {a : Parent} {p : Wire k} {o : Output k} {tr : Trace}
    (eq : packet z pr pub q fuel init u = packet z pr pub q fuel init v)
    (h : Reached z pr pub q fuel init u a p o tr) :
    Reached z pr pub q fuel init v a p o tr ∧
      final z pr pub q fuel init u = final z pr pub q fuel init v := by
  let prog := program pr pub q fuel init (empty z)
  have ⟨hist,c⟩ := stable (step k) prog (le_refl q) v u eq
  have done : (history (step k) q prog u).1 = .inr (some (a,p,o)) := h.1
  have done' : (history (step k) q prog v).1 = .inr (some (a,p,o)) := by rwa [← hist]
  refine ⟨⟨done',?_⟩,c⟩
  obtain ⟨pre,seg,_⟩ := WhirOrderedSchedule.tail pr pub (init := init)
    (after := fun a p o => WhirForkExecution.next (run pr pub q fuel (empty z) a p o)
      fun _ => .pure (some ())) done
  obtain ⟨_,inside,_⟩ := WhirOrderedSchedule.split seg
  have sub := (WhirOrderedSchedule.passed inside inside.2).2
  have truth := (OracleProgram.run_replay (OracleMachine.take (step k) q prog)).truthful (shared v)
  have same := (OracleProgram.run_replay (run pr pub q fuel (empty z) a p o)).replay
    (shared u) (shared v) (fun obs mem => truth obs (by
      change obs ∈ (history (step k) q prog v).2
      rw [← hist]
      exact sub.subset mem))
  exact (congrArg Prod.fst same).trans h.2

theorem determined (r : Readers) (u v : World)
    (eq : packet z pr pub q fuel init u = packet z pr pub q fuel init v)
    (h : u ∈ miss z pr pub q fuel init r) : v ∈ miss z pr pub q fuel init r := by
  obtain ⟨a,p,o,tr,hit,no⟩ := h
  obtain ⟨done,same⟩ := replay z pr pub q fuel init eq hit
  exact ⟨a,p,o,tr,done,fun yes => no (same.symm ▸ yes)⟩

theorem trace {w : World} {a : Parent} {p : Wire k} {o : Output k}
    (ok : Accepted z pr pub q fuel init w a p o) :
    ∃ tr, Reached z pr pub q fuel init w a p o tr := by
  obtain ⟨pre,seg,_⟩ := WhirOrderedSchedule.tail pr pub (init := init)
    (after := fun a p o => WhirForkExecution.next (run pr pub q fuel (empty z) a p o)
      fun _ => .pure (some ())) (q := q) (fuel := fuel) (u := w) (a := a) (p := p) (o := o) ok
  obtain ⟨tr,inside,_⟩ := WhirOrderedSchedule.split seg
  exact ⟨tr,ok,inside.1⟩

/-- Joint cost, charging runs with both failures only once. -/
def risk := ⨅ r, law (late z pr pub q fuel init ∪ miss z pr pub q fuel init r)

theorem attained :
    ∃ r, law (late z pr pub q fuel init ∪ miss z pr pub q fuel init r) =
      risk z pr pub q fuel init :=
  WhirFiniteExecution.minimum (step k) (program pr pub q fuel init (empty z)) q
    (miss z pr pub q fuel init) (late z pr pub q fuel init) (determined z pr pub q fuel init)

def best := (attained z pr pub q fuel init).choose

theorem lower : law (late z pr pub q fuel init) ≤ risk z pr pub q fuel init :=
  le_iInf (fun _ => measure_mono Set.subset_union_left)

theorem upper (r : Readers) : risk z pr pub q fuel init ≤
    law (late z pr pub q fuel init ∪ miss z pr pub q fuel init r) :=
  iInf_le _ r

theorem avoid {w : World} {a : Parent} {p : Wire k} {o : Output k} {tr : Trace}
    (out : w ∉ late z pr pub q fuel init ∪ miss z pr pub q fuel init (best z pr pub q fuel init))
    (ok : Reached z pr pub q fuel init w a p o tr) :
    let r := best z pr pub q fuel init
    let c := final z pr pub q fuel init w
    Initial pr pub r c a p o ∧
    WhirOrderedSchedule.Steps (step k) (program pr pub q fuel init (empty z)) pr pub
      (install z r) o.post p.proof q w tr := by
  have onTime : Timing z pr pub q fuel init w p o tr :=
    Classical.byContradiction fun no => out (Or.inl ⟨a,p,o,tr,ok,no⟩)
  let r := best z pr pub q fuel init
  let c := final z pr pub q fuel init w
  have h : Initial pr pub r c a p o ∧ Points pub r c p o tr :=
    Classical.byContradiction fun no => out (Or.inr ⟨a,p,o,tr,ok,no⟩)
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,onTime⟩

variable {index : ℕ} (attempts : ℕ) (mode : Prelude br ks index k)
    (stages : Parent → WhirLiftTerminal.Stage br ks n m k) (ctx : Digest)

/-- All accepted executions outside the combined event satisfy extraction.
The extra term is an attained minimum, with no numerical estimate assumed. -/
theorem machine (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)
    (link : Link pr fuel attempts mode (jobs stages))
    (hq : q ≤ 2^128) :
    let pub0 := publicData ctx (registered (design (jobs stages)))
    let boot := WhirMultiplicity.prepare (registered (design (jobs stages)))
      (WhirLookupRegistration.before pr fuel attempts br ks mode)
    let r := install z (best z pr pub0 q fuel boot)
    let l := WhirNonceOffsets.initial pr (publicData ctx (registered (design (jobs stages))))
    let sc := schedule (readers k r) pr (publicData ctx (registered (design (jobs stages)))) l
      (@OracleProgramMachine.step (Option (WhirForkVerifier.Result k))) q
    let cfg := build pr l sc
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) + WhirFirstCache.cost q + risk z pr pub0 q fuel boot ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : WhirForkVerifier.Output k),
        let pub := publicData ctx (registered (design (jobs stages)))
        let after := fun a p (o : WhirForkVerifier.Output k) =>
          let data := stage pub a p o.batch o.lin o.fold
          WhirContinuation.check (WhirFinalPath.Setup.build q cfg) fuel (inst pub a p data o.beta)
            data o.beta o.eta o.post p.proof o.table
        let prog := pipeline pr pub (WhirMultiplicity.prepare (registered (design (jobs stages))) (WhirLookupRegistration.before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))
        (history machineStep q prog w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep prog q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered (design (jobs stages)) a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        Seen pr fuel w (history machineStep q prog w).2 (jobs stages a) ∧
        Checked pr fuel attempts w (history machineStep q prog w).2 (design (jobs stages) a).left ∧
        Checked pr fuel attempts w (history machineStep q prog w).2 (design (jobs stages) a).right ∧
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (registered (design (jobs stages)) a).br 1 (e.base 0) (e.base 1) ∧
          Separated (registered (design (jobs stages)) a).ks 2 (e.base 0) (e.base 2) ∧
          Verified (design (jobs stages) a) (e.base 0) (e.base 1) (e.base 2) ∧
          Valid (design (jobs stages) a).left (jobs stages a).layout.left.data (e.base 0) ∧
          Valid (design (jobs stages) a).right (jobs stages a).layout.right.data (e.base 0) ∧
          Sound (stages a) (e.base 0) ∧
          Result left pr machineStep prog q index w i.commitments _ _
            (stages a).left (e.base 0) (e.base 1) ∧
          Result right pr machineStep prog q index w i.commitments _ _
            (stages a).right (e.base 0) (e.base 2) := by
  intro pub boot r l sc cfg
  obtain ⟨exc,sz,h⟩ := WhirOrderedSchedule.machine pr fuel attempts mode stages ctx q
    left right link r hq
  let failures := late z pr pub q fuel boot ∪ miss z pr pub q fuel boot (best z pr pub q fuel boot)
  refine ⟨exc ∪ failures,(measure_union_le _ _).trans
    (add_le_add sz (le_of_eq (attained z pr pub q fuel boot).choose_spec)),?_⟩
  intro w outside a p o pub' after prog machineStep done old d i c aux P
  obtain ⟨out,safe⟩ := not_or.mp outside
  have eq : prog = program pr pub q fuel boot (empty z) :=
    fixed z pr pub q fuel boot (r := r) rfl
  have ok : Accepted z pr pub q fuel boot w a p o := by
    rw [eq] at done
    exact done
  apply h w out a p o done
  · intro actual
    change WhirDecodedReader.Base pr o.preEta a i old (cache machineStep prog q w) o.eta at actual
    rw [eq] at actual
    obtain ⟨tr,hit⟩ := trace z pr pub q fuel boot ok
    obtain ⟨sel,word⟩ := (avoid z pr pub q fuel boot safe hit).1
    exact ⟨sel.trans actual.1,actual.2.trans word⟩
  intro tr ran
  have hit : Reached z pr pub q fuel boot w a p o tr := by
    refine ⟨ok,?_⟩
    rw [← independent z pr pub q fuel (r := r) rfl]
    exact ran
  change WhirOrderedSchedule.Steps machineStep prog pr pub r o.post p.proof q w tr
  rw [eq]
  exact (avoid z pr pub q fuel boot safe hit).2

end
end FormalProof4FHE.HasteBoots.WhirReaderRisk
