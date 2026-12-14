module
public import FormalProof4FHE.HasteBoots.WhirOrderedSchedule

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRepresentative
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


structure Geometry (g : ℕ) where
  w : K
  half : w^(2^16) = -1
  grind : g = 17 ∨ g = 18

variable {g : ℕ} (z : Geometry g) (pr : Digest) [NeZero k] (pub : Public n m k)
    (q fuel : ℕ) (init : Check (Parent × Wire k))

/-- The baseline verifier needs no externally supplied cache data. -/
def empty : Inputs g :=
  ⟨z.w,z.half,z.grind,fun _ _ => none,fun _ _ => none,fun _ _ => none,fun _ _ => none⟩

def setup (r : Inputs g) :=
  let l := WhirNonceOffsets.initial pr pub
  WhirFinalPath.Setup.build q (build pr l (schedule (readers k r) pr pub l
    (@OracleProgramMachine.step (Option (WhirForkVerifier.Result k))) q))

def run (r : Inputs g) (a : Parent) (p : Wire k) (o : Output k) :=
  let d := stage pub a p o.batch o.lin o.fold
  WhirContinuation.program (setup pr pub q r) fuel (inst pub a p d o.beta)
    d o.beta o.eta o.post p.proof o.table

def program (r : Inputs g) :=
  pipeline pr pub init fuel (fun a p o =>
    WhirForkExecution.next (run pr pub q fuel r a p o) fun _ => .pure (some ()))

theorem response {S R : Type} {j B D T : ℕ}
    {e f : WhirOodBinding.Edge S R q B j D T g} (eq : e.w = f.w)
    (out : WhirProofLoop.Output j) (op : WhirProofRounds.Opening j) :
    WhirProofLoop.responseAt q e out op = WhirProofLoop.responseAt q f out op := by
  funext i
  rw [WhirProofLoop.responseAt,WhirProofLoop.responseAt,eq]

/-- Only the profiles and evaluation generators enter the continuation. -/
theorem independent {r : Inputs g} (eq : r.w = z.w) (a : Parent) (p : Wire k) (o : Output k) :
    run pr pub q fuel r a p o = run pr pub q fuel (empty z) a p o := by
  have p0 : (setup pr pub q r).first.profile = (setup pr pub q (empty z)).first.profile :=
    Eq.trans (b := pr) rfl rfl
  have w0 : (setup pr pub q r).first.w = (setup pr pub q (empty z)).first.w := eq
  have p1 : (setup pr pub q r).second.profile = (setup pr pub q (empty z)).second.profile :=
    Eq.trans (b := pr) rfl rfl
  have w1 : (setup pr pub q r).second.w = (setup pr pub q (empty z)).second.w := congrArg (fun x : K => x*x) w0
  have p2 : (setup pr pub q r).third.profile = (setup pr pub q (empty z)).third.profile :=
    Eq.trans (b := pr) rfl rfl
  have w2 : (setup pr pub q r).third.w = (setup pr pub q (empty z)).third.w := congrArg (fun x => x*x) w1
  have p3 : (setup pr pub q r).last.profile = (setup pr pub q (empty z)).last.profile :=
    Eq.trans (b := pr) rfl rfl
  have w3 : (setup pr pub q r).last.w = (setup pr pub q (empty z)).last.w := congrArg (fun x => x*x) w2
  simp only [run,WhirContinuation.program,WhirContinuation.one,WhirContinuation.two,
    WhirContinuation.three,WhirContinuation.finalWeights,WhirProofLoop.roundProgram,
    WhirProofLoop.saved,WhirProofLoop.shift,WhirProofLoop.startResponse,
    response q w1,response q w2,p0,p1,p2,p3,w0,w1,w2,w3]

theorem fixed {r : Inputs g} (eq : r.w = z.w) :
    program pr pub q fuel init r = program pr pub q fuel init (empty z) := by
  simp only [program,independent z pr pub q fuel eq]

abbrev step (k : ℕ) := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))

def final (w : World) := cache (step k) (program pr pub q fuel init (empty z)) q w

def Accepted (w : World) (a : Parent) (p : Wire k) (o : Output k) :=
  (history (step k) q (program pr pub q fuel init (empty z)) w).1 = .inr (some (a,p,o))

def Reached (w : World) (a : Parent) (p : Wire k) (o : Output k) (tr : Trace) :=
  Accepted z pr pub q fuel init w a p o ∧
    (OracleProgram.run (run pr pub q fuel (empty z) a p o) (shared w)).run.1 = some tr

def first (p : Wire k) (o : Output k) (tr : Trace) :=
  key 0 p.proof.initial.msg (after o.post tr.first)
def second (p : Wire k) (_ : Output k) (tr : Trace) :=
  key 1 p.proof.second.msg (after tr.first.reply.post tr.second)
def third (p : Wire k) (_ : Output k) (tr : Trace) :=
  key 2 p.proof.third.msg (after tr.second.reply.post tr.third)

variable (G : Set World)

def initial (xs : Input) (w : World) :=
  w ∈ G ∧ ∃ a p o, Accepted z pr pub q fuel init w a p o ∧ o.preEta = xs

def atPoint (f : Wire k → Output k → Trace → Input) (xs : Input) (w : World) :=
  w ∈ G ∧ ∃ a p o tr, Reached z pr pub q fuel init w a p o tr ∧ f p o tr = xs

def sample (f : Input → World → Prop) (xs : Input) : Cache :=
  if h : ∃ w, f xs w then final z pr pub q fuel init h.choose else fun _ => none

theorem agree {f : Input → World → Prop} {xs : Input} {w : World} {P : Cache → Prop}
    (mem : f xs w) (same : ∀ v, f xs v → P (final z pr pub q fuel init v)) :
    P (sample z pr pub q fuel init f xs) := by
  have ex : ∃ v, f xs v := ⟨w,mem⟩
  rw [sample,dite_eq_left ex]
  exact same _ ex.choose_spec

/-- Select one accepting run separately for each prefix and round.
The comparison class G is fixed before choosing any representative. -/
def canonical : Inputs g :=
  let read := sample z pr pub q fuel init
  let lookup := atPoint z pr pub q fuel init G
  ⟨z.w,z.half,z.grind,read (initial z pr pub q fuel init G),
    read (lookup first),read (lookup second),read (lookup third)⟩

/-- Compare decoded values only between successful runs with the same prefix. -/
def Stable (w : World) (a : Parent) (p : Wire k) (o : Output k) :=
  let i := inst pub a p (stage pub a p o.batch o.lin o.fold) o.beta
  let c := final z pr pub q fuel init w
  ∀ v, initial z pr pub q fuel init G o.preEta v →
    let f := final z pr pub q fuel init v
    WhirForkCache.select pr o.preEta f = WhirForkCache.select pr o.preEta c ∧
    WhirSharedPath.sourceWord i c o.eta = WhirSharedPath.sourceWord i f o.eta

def Consistent (w : World) (p : Wire k) (o : Output k) (tr : Trace) :=
  let c := final z pr pub q fuel init w
  let lookup := atPoint z pr pub q fuel init G
  let other := final z pr pub q fuel init
  (∀ v, lookup first (first p o tr) v →
    Extension pub.ctx 1 c (other v) p.proof.initial.msg.nextRoot 13 3) ∧
  (∀ v, lookup second (second p o tr) v →
    Extension pub.ctx 2 c (other v) p.proof.second.msg.nextRoot 12 3) ∧
  (∀ v, lookup third (third p o tr) v →
    Extension pub.ctx 3 c (other v) p.proof.third.msg.nextRoot 13 1)

def Timing (w : World) (p : Wire k) (_o : Output k) (tr : Trace) :=
  WhirOrderedSchedule.Timing (step k) (program pr pub q fuel init (empty z))
    pr p.proof q w tr

theorem recover {w : World} {a : Parent} {p : Wire k} {o : Output k} {tr : Trace}
    (mem : w ∈ G) (ok : Reached z pr pub q fuel init w a p o tr)
    (same : Consistent z pr pub q fuel init G w p o tr)
    (order : Timing z pr pub q fuel init w p o tr) :
    WhirOrderedSchedule.Steps (step k) (program pr pub q fuel init (empty z)) pr pub
      (canonical z pr pub q fuel init G) o.post p.proof q w tr := by
  obtain ⟨h1,h2,h3⟩ := same
  have hit (f : Wire k → Output k → Trace → Input) :
      atPoint z pr pub q fuel init G f (f p o tr) w := ⟨mem,a,p,o,tr,ok,rfl⟩
  refine ⟨?_,?_,?_,order⟩
  · exact agree z pr pub q fuel init (P := fun c =>
      Extension pub.ctx 1 (final z pr pub q fuel init w) c p.proof.initial.msg.nextRoot 13 3)
      (hit first) h1
  · exact agree z pr pub q fuel init (P := fun c =>
      Extension pub.ctx 2 (final z pr pub q fuel init w) c p.proof.second.msg.nextRoot 12 3)
      (hit second) h2
  · exact agree z pr pub q fuel init (P := fun c =>
      Extension pub.ctx 3 (final z pr pub q fuel init w) c p.proof.third.msg.nextRoot 13 1)
      (hit third) h3

theorem base {w : World} {a : Parent} {p : Wire k} {o : Output k} {old : Cache}
    (mem : w ∈ G) (ok : Accepted z pr pub q fuel init w a p o)
    (same : Stable z pr pub q fuel init G w a p o) :
    let i := inst pub a p (stage pub a p o.batch o.lin o.fold) o.beta
    WhirDecodedReader.Base pr o.preEta a i old (final z pr pub q fuel init w) o.eta →
    WhirDecodedReader.Base pr o.preEta a i old
      ((canonical z pr pub q fuel init G).initial o.preEta) o.eta := by
  intro i h
  have hit : initial z pr pub q fuel init G o.preEta w := ⟨mem,a,p,o,ok,rfl⟩
  apply agree z pr pub q fuel init
    (P := fun f => WhirDecodedReader.Base pr o.preEta a i old f o.eta) hit
  intro v hv
  obtain ⟨parent,word⟩ := same v hv
  exact ⟨parent.trans h.1,h.2.trans word⟩

variable {index : ℕ} (attempts : ℕ) (mode : Prelude br ks index k)
    (stages : Parent → WhirLiftTerminal.Stage br ks n m k) (ctx : Digest)

/-- No cache functions are parameters. For a fixed comparison class, matching
successful executions must agree on the decoded values used in this run. -/
theorem machine (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)
    (link : Link pr fuel attempts mode (jobs stages))
    (hq : q ≤ 2^128) :
    let pub0 := publicData ctx (registered (design (jobs stages)))
    let boot := WhirMultiplicity.prepare (registered (design (jobs stages)))
      (WhirLookupRegistration.before pr fuel attempts br ks mode)
    let r := canonical z pr pub0 q fuel boot G
    let l := WhirNonceOffsets.initial pr (publicData ctx (registered (design (jobs stages))))
    let sc := schedule (readers k r) pr (publicData ctx (registered (design (jobs stages)))) l
      (@OracleProgramMachine.step (Option (WhirForkVerifier.Result k))) q
    let cfg := build pr l sc
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) + WhirFirstCache.cost q ∧
      ∀ w ∉ exc, w ∈ G → ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : WhirForkVerifier.Output k),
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
        Stable z pr pub q fuel boot G w a p o →
        (∀ tr, Reached z pr pub q fuel boot w a p o tr →
          Consistent z pr pub q fuel boot G w p o tr ∧ Timing z pr pub q fuel boot w p o tr) →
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
  refine ⟨exc,sz,?_⟩
  intro w out mem a p o pub' after prog machineStep done old d i c aux P same tracked
  have eq : prog = program pr pub q fuel boot (empty z) :=
    fixed z pr pub q fuel boot (r := r) rfl
  have ok : Accepted z pr pub q fuel boot w a p o := by
    rw [eq] at done
    exact done
  apply h w out a p o done
  · intro actual
    change WhirDecodedReader.Base pr o.preEta a i old (cache machineStep prog q w) o.eta at actual
    rw [eq] at actual
    exact base z pr pub q fuel boot G mem ok same actual
  intro tr ran
  have hit : Reached z pr pub q fuel boot w a p o tr := by
    refine ⟨ok,?_⟩
    rw [← independent z pr pub q fuel (r := r) rfl]
    exact ran
  obtain ⟨consistent,order⟩ := tracked tr hit
  change WhirOrderedSchedule.Steps machineStep prog pr pub r o.post p.proof q w tr
  rw [eq]
  exact recover z pr pub q fuel boot G mem hit consistent order

end
end FormalProof4FHE.HasteBoots.WhirRepresentative
