module
public import FormalProof4FHE.HasteBoots.WhirProofLoop

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirForkVerifier
open WhirGoldFour (K)
open WhirForkExecution (Passed Check next split scalar sampled returned Gate gate gate_ok)
open WhirAuxWire (Path Proof Pair Cross multFrame crossFrame)
open WhirAuxFork (Parent fork child Observed)
open WhirForkPath (Public context child_size)
open WhirGateLoop (Batch Checks result)
open WhirGateLayout (book terminal)
open WhirGateCubic (Correct)
open WhirClaimWords (Flags combine)
open WhirGroupSlots (Info)
open WhirMultiProof (Quartic extValue)
open WhirSharedPath (Instance pack suffix)
open WhirSharedMachine (history shared)
open WhirAuxBatch (linTag foldTag betaTag)
open WhirSharedSumcheck (etaTag)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory
noncomputable section

structure Wire (k : ℕ) where
  mult : Pair
  gates : Gate k
  cross : Cross
  groups : Info
  flags : Flags
  root : Digest
  mask : Quartic
  proof : WhirProofLoop.Proof

structure Output (k : ℕ) where
  batch : Batch k
  lin : K
  fold : K
  beta : K
  eta : K
  preEta : Input
  post : Input
  table : WhirGroupSlots.Table

variable {n m k : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k)
    (parent : Parent) (wire : Wire k)

def stage (b : Batch k) (lin fold : K) :=
  let c := pub.circuit parent
  let other : WhirStageWeights.Other :=
    ⟨pub.br parent,pub.ks parent,extValue (wire.mult 0),extValue (wire.mult 1),
      fun i => extValue (wire.cross i)⟩
  WhirStageWeights.data (book c) (terminal c (result b)) other lin fold

def inst (d : WhirBatchBridge.Data) (beta : K) : Instance :=
  ⟨WhirForkCache.commits pub.ctx parent,wire.groups,combine d beta wire.flags,wire.root,wire.mask⟩

def beginChild : Check Transcript :=
  OracleProgram.bind (fork pr parent) fun result => .pure result.2.bytes

/-- Successful classical prefix through the shared eta request. -/
def verify (fuel : ℕ) : Check (Output k) :=
  next (beginChild pr parent) fun first =>
  next (scalar pr fuel linTag (first.input ++ multFrame wire.mult)) fun lin =>
  next (gate pr fuel wire.gates lin.1) fun checked =>
  next (scalar pr fuel foldTag checked.1) fun fold =>
  next (scalar pr fuel betaTag (fold.1 ++ crossFrame wire.cross)) fun beta =>
  let d := stage pub parent wire checked.2 lin.2 fold.2
  next (WhirProofProgram.prepare wire.groups (WhirForkCache.commits pub.ctx parent)
    wire.proof.firstPath.paths.length) fun table =>
  let pe := beta.1 ++ suffix (inst pub parent wire d beta.2)
  next (scalar pr fuel etaTag pe) fun eta =>
    .pure (some ⟨checked.2,lin.2,fold.2,beta.2,eta.2,pe,eta.1,table⟩)

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

theorem started {w : World} {t : Transcript}
    (h : Passed w (history step q start w).2 (beginChild pr parent) t) :
    Observed pr parent w step start q ∧ t = child pr parent w := by
  simp only [Passed,beginChild,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil] at h
  exact ⟨h.2,Option.some.inj (h.1.symm.trans (WhirAuxFork.actual pr parent w))⟩

structure Accepted (w : World) (o : Output k) where
  forked : Observed pr parent w step start q
  ok : Checks o.batch
  path : Path pr (context pr pub parent) w (history step q start w).2 ⟨wire.mult,o.batch,wire.cross⟩
  initial : path.child = (child pr parent w).input
  framed : path.later = suffix (inst pub parent wire (stage pub parent wire o.batch o.lin o.fold) o.beta)
  key : path.c ++ path.later = o.preEta
  lin : path.lin = o.lin
  fold : path.fold = o.fold
  beta : path.beta = o.beta
  eta : path.eta = o.eta
  post : path.post = o.post
  prepared : Passed w (history step q start w).2
    (WhirProofProgram.prepare wire.groups (WhirForkCache.commits pub.ctx parent)
      wire.proof.firstPath.paths.length) o.table

theorem replay {w : World} {fuel : ℕ} {o : Output k}
    (h : Passed w (history step q start w).2 (verify pr pub parent wire fuel) o) :
    Nonempty (Accepted pr pub parent wire step start q w o) := by
  obtain ⟨first,hf,h⟩ := split h
  obtain ⟨obs,rfl⟩ := started pr parent step start q hf
  obtain ⟨lin,hl,h⟩ := split h
  obtain ⟨b,hg,h⟩ := split h
  obtain ⟨fold,hd,h⟩ := split h
  obtain ⟨beta,hb,h⟩ := split h
  obtain ⟨table,prepared,h⟩ := split h
  obtain ⟨eta,he,h⟩ := split h
  obtain rfl := returned h
  obtain ⟨checks,extra,eq,⟨run⟩⟩ := gate_ok pr fuel wire.gates hg
  have second := sampled pr fuel hd
  rw [eq] at second
  exact ⟨obs,checks,⟨_,_,extra,_,_,_,_,_,_,_,_,child_size pr parent w,sampled pr fuel hl,
    run,second,sampled pr fuel hb,sampled pr fuel he⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,prepared⟩

variable {g : ℕ} (slots : Fin 8 → WhirAuthenticatedChain.Slot S R)

theorem sound (cfg : WhirFinalPath.Setup S R q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q ∧
      ∀ w ∉ exc, ∀ (a : Parent) (p : Wire k) (fuel : ℕ) (o : Output k),
        Passed w (history step q start w).2 (verify pr pub a p fuel) o →
        let old := oldAt step start q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := pub.circuit a
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence step start q slots w aux i old d o.beta o.eta →
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ extraction : Extraction (P.frame aux.first.toConfig),
          (cross extraction P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (extraction.base 0) (extraction.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (extraction.base 0) (extraction.base 3) = 0) ∧
          Correct c (extraction.base 0) (extraction.base 3) := by
  obtain ⟨e,se,he⟩ := WhirForkPath.scheduled pr pub step start q slots cfg hq
  refine ⟨e,se,?_⟩
  intro w out a p fuel o pass old d i c aux P run
  obtain ⟨h⟩ := replay pr pub a p step start q pass
  have usePath := he w out a h.forked ⟨p.mult,o.batch,p.cross⟩ h.path p.groups p.flags p.root p.mask h.initial
  have eq : WhirAuxWire.data pr (context pr pub a) ⟨p.mult,o.batch,p.cross⟩ h.path (fun _ => 0) = d := by
    change stage pub a p o.batch h.path.lin h.path.fold = d
    rw [h.lin,h.fold]
  rw [eq,h.beta,h.eta,h.key] at usePath
  exact usePath h.framed h.ok run

abbrev Result (k : ℕ) := Parent × Wire k × Output k

variable (before : Check (Parent × Wire k)) (fuel : ℕ)
    (after : Parent → Wire k → Output k → Check Unit)

/-- The prelude may choose the parent and proof adaptively. The continuation
gets the actual post-eta transcript, including its receipt. -/
def pipeline : Check (Result k) :=
  next before fun input =>
  next (verify pr pub input.1 input.2 fuel) fun o =>
  next (after input.1 input.2 o) fun _ => .pure (some (input.1,input.2,o))

theorem completed {A : Type} (program : Check A) (w : World) (x : A)
    (done : (history OracleProgramMachine.step q program w).1 = .inr (some x)) :
    Passed w (history OracleProgramMachine.step q program w).2 program x := by
  rw [history,OracleProgramMachine.take_program] at done ⊢
  have eq := congrArg (fun p => (OracleProgram.run p (shared w)).run)
    (NativeProgramPrefix.take_resume q program)
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,done] at eq
  simp only [NativeProgramPrefix.resume,OracleProgram.run,CanonicalTranscriptSampler.run_pure,
    List.append_nil] at eq
  rw [Passed,← eq]
  exact ⟨rfl,List.Sublist.refl _⟩

theorem segment (w : World) (a : Parent) (p : Wire k) (o : Output k)
    (done : (history OracleProgramMachine.step q (pipeline pr pub before fuel after) w).1 =
      .inr (some (a,p,o))) :
    let log := (history OracleProgramMachine.step q (pipeline pr pub before fuel after) w).2
    Passed w log before (a,p) ∧ Passed w log (verify pr pub a p fuel) o ∧
    Passed w log (after a p o) () := by
  have h := completed q _ w _ done
  obtain ⟨⟨u,v⟩,prefixOk,h⟩ := split h
  obtain ⟨res,middle,h⟩ := split h
  obtain ⟨⟨⟩,last,h⟩ := split h
  have eq : (u,v,res) = (a,p,o) := returned h
  obtain ⟨rfl,rfl,rfl⟩ := (show u = a ∧ v = p ∧ res = o from by simpa only [Prod.mk.injEq] using eq)
  exact ⟨prefixOk,middle,last⟩

abbrev Machine (k : ℕ) := Check (Result k)

theorem machine
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q ∧
      ∀ w ∉ exc, ∀ (a : Parent) (p : Wire k) (o : Output k),
        let program := pipeline pr pub before fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := pub.circuit a
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ extraction : Extraction (P.frame aux.first.toConfig),
          (cross extraction P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (extraction.base 0) (extraction.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (extraction.base 0) (extraction.base 3) = 0) ∧
          Correct c (extraction.base 0) (extraction.base 3) := by
  obtain ⟨e,se,he⟩ := sound pr pub OracleProgramMachine.step (pipeline pr pub before fuel after)
    q markers cfg hq
  refine ⟨e,se,?_⟩
  intro w out a p o program machineStep done
  exact he w out a p fuel o (segment pr pub q before fuel after w a p o done).2.1

end
end FormalProof4FHE.HasteBoots.WhirForkVerifier
