module
public import FormalProof4FHE.HasteBoots.WhirLookupGroups
public import FormalProof4FHE.HasteBoots.WhirLookupWeights

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDeltaExecution
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open NativeRootMessage (Digest)
open WhirSharedMachine (shared history)
open WhirForkExecution (Check Passed next returned checked scalar sampled Series)
open WhirPriorScalars (Request View Ready stop)
open WhirDeltaParent (Parent fork child Observed deltaTag)
open WhirDeltaTransfer (Reader Receipt)
open WhirMultiplicity (Registration)
open WhirDeltaGroups (atDelta)
open WhirCacheAgreement (Commitments)
noncomputable section

variable (pr : Digest) (fuel : ℕ)

def draws : (n : ℕ) → (Fin n → Request) → (Fin n → Input) → Input → Check (Series n)
  | 0, _, _, pre => .pure (some ⟨pre,Fin.elim0⟩)
  | n+1, plan, gaps, pre =>
    let xs := pre ++ gaps 0
    WhirForkExecution.guard (xs.length = (plan 0).pos) <|
    next (scalar pr fuel (plan 0).tag xs) fun h =>
    next (draws n (Fin.tail plan) (Fin.tail gaps) h.1) fun t =>
    .pure (some ⟨t.post,Fin.cons h.2 t.xs⟩)

variable {n : ℕ} {w : World} {log : List Observation}
theorem recorded {plan : Fin n → Request} {gaps : Fin n → Input} {pre : Input} {out : Series n}
    (ok : Passed w log (draws pr fuel n plan gaps pre) out) :
    pre <+: out.post ∧ ∀ all : Input, out.post <+: all →
      ∀ i, WhirGateLoop.Recorded pr w log all (plan i).tag (plan i).pos (out.xs i) := by
  induction n generalizing pre with
  | zero =>
    rw [draws] at ok
    rw [← returned ok]
    exact ⟨List.prefix_refl _,fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    rw [draws] at ok
    obtain ⟨len,ok⟩ := checked ok
    obtain ⟨a,h,ok⟩ := WhirForkExecution.split ok
    obtain ⟨t,ht,last⟩ := WhirForkExecution.split ok
    rw [← returned last]
    obtain ⟨sub,rest⟩ := ih ht
    have done := sampled pr fuel h
    refine ⟨(List.prefix_append _ _).trans ((WhirGateLoop.receipt done).2.trans sub),?_⟩
    intro all top i
    cases i using Fin.cases with
    | zero => exact WhirGateLoop.record done len (sub.trans top)
    | succ i => exact rest all top i

theorem ready {plan : Fin n → Request} {gaps : Fin n → Input} {pre : Input} {out : Series n}
    (ok : Passed w log (draws pr fuel n plan gaps pre) out) (suffix : Input) :
    Ready pr (out.post ++ suffix) plan w out.xs := by
  intro i
  obtain ⟨len,post,f,st,done,eq,_⟩ := (recorded pr fuel ok).2 _ (List.prefix_append _ suffix) i
  rw [ite_eq_left (show stop pr (plan i) ≤ _ from len)]
  exact ⟨f,st,_,done,eq⟩

structure Branch (n : ℕ) where
  parent : Parent
  gaps : Fin n → Input
  suffix : Input

def beginChild (p : Parent) : Check Transcript :=
  OracleProgram.bind (fork pr p) fun result => .pure result.2.bytes

def verify (rd : Reader n) (b : Branch n) : Check (Registration × (ℕ → K)) :=
  next (beginChild pr b.parent) fun t =>
  next (draws pr fuel n rd.plan b.gaps t.input) fun ds =>
  let pre := ds.post ++ b.suffix
  next (scalar pr fuel deltaTag pre) fun z =>
  let a := atDelta (rd.record b.parent pre ds.xs) z.2
  next (.pure (WhirLookupWeights.build a)) fun weights =>
  .pure (some (a,weights))

variable {S R : Type} {step : S → OracleMachine.Command S R} {start : S} {q : ℕ}
variable {rd : Reader n} {b : Branch n} {a : Registration} {weights : ℕ → K}

theorem verified {j : Fin 4} {c : Commitments}
    (aux : c.roots 0 = b.parent.aux) (mult : c.roots j = b.parent.mult)
    (ok : Passed w (history step q start w).2 (verify pr fuel rd b) (a,weights)) :
    Receipt step start q pr b.parent.early.length rd.source j w c a ∧
    (∀ g i, (a.groups g).denom i ≠ 0) ∧
    (∀ i : Fin a.length, weights i.val * a.delta = WhirMultiplicity.vector a j i.val) := by
  unfold verify at ok
  obtain ⟨t,ht,ok⟩ := WhirForkExecution.split ok
  simp only [Passed,beginChild,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil] at ht
  have eq : t = child pr b.parent w := Option.some.inj (ht.1.symm.trans (WhirDeltaParent.actual _ _ _))
  subst t
  obtain ⟨ds,hd,ok⟩ := WhirForkExecution.split ok
  obtain ⟨z,hz,ok⟩ := WhirForkExecution.split ok
  obtain ⟨v,hv,last⟩ := WhirForkExecution.split ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned last)
  have success : WhirLookupWeights.build _ = some v := hv.1
  refine ⟨⟨b.parent,ds.post ++ b.suffix,z.1,rd.record b.parent (ds.post ++ b.suffix) ds.xs,rfl,ht.2,
    (recorded pr fuel hd).1.trans (List.prefix_append _ _),sampled pr fuel hz,
    ?_,rfl,aux,mult⟩,?_,WhirLookupWeights.installed _ success j⟩
  · obtain ⟨N,stable⟩ := WhirPriorScalars.stable pr _ _ _ _ (ready pr fuel hd b.suffix)
    exact ⟨N,fun f hf => congrArg (rd.record b.parent (ds.post ++ b.suffix)) (stable f hf)⟩
  intro g i zero
  have bad := (WhirLookupWeights.rejected _).mpr ⟨g,i,zero⟩
  rw [success] at bad
  contradiction

open WhirMultiplicity (Body Lookup prepare publicData circuit)
open WhirForkVerifier (Machine Result Wire Output pipeline stage inst)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirDeltaGroups (Separated)
open WhirLookupGroups (extra)

abbrev Built := Registration × (ℕ → K)

structure Prelude (r s k : ℕ) where
  first : Check (Branch r)
  second : Branch r → Built → Check (Branch s)
  finish : Branch r → Built → Branch s → Built → Check (WhirAuxFork.Parent × Body k)

variable {m k r s g : ℕ} (br : Reader r) (ks : Reader s) (mode : Prelude r s k)

def before : Check (WhirAuxFork.Parent × Body k) :=
  next mode.first fun left =>
  next (verify pr fuel br left) fun x =>
  next (mode.second left x) fun right =>
  next (verify pr fuel ks right) fun y =>
  mode.finish left x right y

variable (ctx : Digest) (spec : WhirAuxFork.Parent → Lookup n m k)
    (index bLimit kLimit : ℕ)

/-- The residual wiring obligations concern the finish step only. -/
def Linked :=
  ∀ w log l x t y p body, Passed w log (mode.finish l x t y) (p,body) →
    let c := WhirForkCache.commits ctx p
    l.parent.early.length = index ∧ t.parent.early.length = index ∧
    c.roots 0 = l.parent.aux ∧ c.roots 1 = l.parent.mult ∧
    c.roots 0 = t.parent.aux ∧ c.roots 2 = t.parent.mult ∧
    (spec p).br = x.1 ∧ (spec p).ks = y.1 ∧
    (spec p).br.count ≤ bLimit ∧ (spec p).ks.count ≤ kLimit

variable [NeZero k] (q : ℕ) (after : WhirAuxFork.Parent → Wire k → Output k → Check Unit)
theorem machine (link : Linked mode ctx spec index bLimit kLimit)
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        extra q bLimit kLimit ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx spec
        let program := pipeline pr pub (prepare spec (before pr fuel br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (spec a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (spec a).br 1 (e.base 0) (e.base 1) ∧
          Separated (spec a).ks 2 (e.base 0) (e.base 2) := by
  obtain ⟨exc,size,good⟩ := WhirLookupGroups.machine ctx spec (before pr fuel br ks mode)
    pr q fuel after index br.source ks.source bLimit kLimit markers cfg hq
  refine ⟨exc,size,?_⟩
  intro u out a p o pub prog st done old d i c aux P run
  have head := (WhirForkVerifier.segment pr pub q (prepare spec (before pr fuel br ks mode))
    fuel after u a p o done).1
  obtain ⟨⟨pa,body⟩,h,last⟩ := WhirForkExecution.split head
  have eq := (Prod.mk.inj (returned last)).1
  subst pa
  obtain ⟨left,_,h⟩ := WhirForkExecution.split h
  obtain ⟨⟨x,v⟩,hx,h⟩ := WhirForkExecution.split h
  obtain ⟨right,_,h⟩ := WhirForkExecution.split h
  obtain ⟨⟨y,z⟩,hy,h⟩ := WhirForkExecution.split h
  obtain ⟨il,ir,al,ml,ar,mr,ex,ey,nb,nk⟩ := link _ _ _ _ _ _ _ _ h
  apply good u out a p o done nb nk _ _ run
  · rw [← il,ex]
    exact (verified pr fuel al ml hx).1
  · rw [← ir,ey]
    exact (verified pr fuel ar mr hy).1
end
end FormalProof4FHE.HasteBoots.WhirDeltaExecution
