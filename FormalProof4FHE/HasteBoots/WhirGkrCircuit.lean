module
public import FormalProof4FHE.HasteBoots.WhirGkrLayer

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrCircuit
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots count)
open WhirTopCircuit (Design separate base both)
open WhirGkrLayout (Chain Products Equations gateAt rowAt indices positions gateRange rowRange)
open WhirGkrLayer (patch Endpoints endpoints)
open WhirGateLayout (Circuit)
open WhirGateCubic (Correct)
open WhirAuxBuilder (Patch Disjoint Holds install)
open WhirMultiplicity (Lookup circuit)
open WhirDeltaGroups (Separated)
noncomputable section

variable {m n k : ℕ} {I J U V : Type}
    (p : Patch I J n m) (r : Patch U V n m) (l : Lookup n m k)

def merge : Patch (I ⊕ U) (J ⊕ V) n m :=
  ⟨Sum.elim p.mul r.mul,Sum.elim p.pos r.pos,Sum.elim p.eqn r.eqn⟩

theorem combine (hp : Disjoint p l) (hr : Disjoint r l)
    (gates : ∀ i u, (p.mul i).idx ≠ (r.mul u).idx)
    (eqns : ∀ j v, p.pos j ≠ r.pos v) : Disjoint (merge p r) l := by
  refine ⟨?_,separate hp.rows hr.rows eqns,?_,?_⟩
  · intro u v h
    apply separate hp.gates hr.gates gates
    cases u <;> cases v <;> exact h
  · rintro (j|v)
    · exact hp.br j
    · exact hr.br v
  · rintro (j|v)
    · exact hp.ks j
    · exact hr.ks v

theorem split {a g : Memory} (ok : Holds a g (merge p r)) : Holds a g p ∧ Holds a g r :=
  ⟨⟨fun i => ok.1 (.inl i),fun j => ok.2 (.inl j)⟩,
   ⟨fun i => ok.1 (.inr i),fun j => ok.2 (.inr j)⟩⟩

structure Plan (br ks : Setup) (n m k : ℕ) where
  template : Circuit n m k
  left : Chain br n m
  right : Chain ks n m
  claims : WhirAuxWire.Pair
  gates : left.stage.loc.gateBase + 5*slots br.keys + 3*(br.layers*slots br.keys) ≤
    right.stage.loc.gateBase
  equations : left.stage.mult.val < right.stage.loc.eqBase

variable {br ks : Setup} (d : Plan br ks n m k)

def design : Design br ks n m k :=
  ⟨d.template,d.left.stage,d.right.stage,d.claims,
   (Nat.le_add_right _ _).trans d.gates,d.equations⟩

def inner := merge (patch d.left) (patch d.right)
def full := merge (both (design d)) (inner d)
def spec := install (full d) (base (design d))

theorem middle : Disjoint (inner d) (base (design d)) := by
  have order := d.equations
  have endR := d.right.stage.follows
  have ranges := d.gates
  refine combine _ _ _ ⟨indices d.left,positions d.left,?_,?_⟩
    ⟨indices d.right,positions d.right,?_,?_⟩ ?_ ?_
  · intro j
    exact fun eq => (rowRange d.left j).2.ne (congrArg Fin.val eq)
  · intro j
    have h := (rowRange d.left j).2
    change rowAt d.left j ≠ d.right.stage.mult
    exact ne_of_lt (show (rowAt d.left j).val < d.right.stage.mult.val by omega)
  · intro j
    have h := (rowRange d.right j).1
    change rowAt d.right j ≠ d.left.stage.mult
    exact ne_of_gt (show d.left.stage.mult.val < (rowAt d.right j).val by omega)
  · intro j
    exact fun eq => (rowRange d.right j).2.ne (congrArg Fin.val eq)
  · intro i u
    have h := (gateRange d.left i).2
    have t := (gateRange d.right u).1
    exact ne_of_lt (show (gateAt d.left i).val < (gateAt d.right u).val by omega)
  · intro i u
    have h := (rowRange d.left i).2
    have t := (rowRange d.right u).1
    exact ne_of_lt (show (rowAt d.left i).val < (rowAt d.right u).val by omega)

theorem allRows : Disjoint (full d) (base (design d)) := by
  have order := d.equations
  have lm := d.left.stage.follows
  have ranges := d.gates
  refine combine _ _ _ (WhirTopCircuit.disjoint _) (middle d) ?_ ?_
  · rintro (⟨i,j⟩|⟨i,j⟩) (u|u) eq
    all_goals
      have hi := i.isLt
      have hj := j.isLt
      have same := congrArg Fin.val eq

    · have h := (gateRange d.left u).1
      exact (show d.left.stage.loc.gateBase + 5*i.val + j.val ≠ (gateAt d.left u).val by omega) same
    · have h := (gateRange d.right u).1
      exact (show d.left.stage.loc.gateBase + 5*i.val + j.val ≠ (gateAt d.right u).val by omega) same
    · have h := (gateRange d.left u).2
      exact (show d.right.stage.loc.gateBase + 5*i.val + j.val ≠ (gateAt d.left u).val by omega) same
    · have h := (gateRange d.right u).1
      exact (show d.right.stage.loc.gateBase + 5*i.val + j.val ≠ (gateAt d.right u).val by omega) same
  · rintro (⟨i,j⟩|⟨i,j⟩) (u|u) eq
    all_goals
      have hi := i.isLt
      have hj := j.isLt
      have same := congrArg Fin.val eq
    · have h := (rowRange d.left u).1
      exact (show d.left.stage.loc.eqBase + 3*i.val + j.val ≠ (rowAt d.left u).val by omega) same
    · have h := (rowRange d.right u).1
      exact (show d.left.stage.loc.eqBase + 3*i.val + j.val ≠ (rowAt d.right u).val by omega) same
    · have h := (rowRange d.left u).2
      exact (show d.right.stage.loc.eqBase + 3*i.val + j.val ≠ (rowAt d.left u).val by omega) same
    · have h := (rowRange d.right u).1
      exact (show d.right.stage.loc.eqBase + 3*i.val + j.val ≠ (rowAt d.right u).val by omega) same


structure Verified (a b h : Memory) : Prop where
  brTop : WhirTopFraction.Result a br d.left.stage.top d.left.stage.draws d.left.stage.delta b
  ksTop : WhirTopFraction.Result a ks d.right.stage.top d.right.stage.draws d.right.stage.delta h
  brLayers : ∀ j, Endpoints d.left j a
  ksLayers : ∀ j, Endpoints d.right j a

theorem verified (a g b h : Memory)
    (ok : Correct (circuit (spec d)) a g)
    (zero : ∀ i, ((circuit (spec d)).equations i).value a g = 0)
    (hb : Separated (spec d).br 1 a b) (hk : Separated (spec d).ks 2 a h) :
    Verified d a b h := by
  have rows := WhirAuxBuilder.holds a g _ _ (allRows d) ok zero
  obtain ⟨tops,rest⟩ := split _ _ rows
  obtain ⟨left,right⟩ := split _ _ rest
  exact ⟨WhirTopFraction.result a g br d.left.stage.top d.left.stage.loc _ _ b 1
    ⟨fun i => tops.1 (.inl i),fun j => tops.2 (.inl j)⟩ hb,
    WhirTopFraction.result a g ks d.right.stage.top d.right.stage.loc _ _ h 2
    ⟨fun i => tops.1 (.inr i),fun j => tops.2 (.inr j)⟩ hk,
    fun j => endpoints d.left j a g left,fun j => endpoints d.right j a g right⟩

open WhirMultiplicity (prepare publicData)
open WhirForkVerifier (Machine Result Wire Output pipeline stage inst)
open WhirGateLayout (terminal)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirLookupRegistration (Agrees Prelude before)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkExecution (Check)
open InputIndexedOracle (World law)

variable {index g : ℕ} (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (ctx : Digest) (design : WhirAuxFork.Parent → Plan br ks n m k)
def registered (a : WhirAuxFork.Parent) := spec (design a)
variable [NeZero k] (q : ℕ) (after : WhirAuxFork.Parent → Wire k → Output k → Check Unit)
theorem machine (link : Agrees pr fuel attempts br ks mode (registered design))
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx (registered design)
        let program := pipeline pr pub (prepare (registered design) (before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered design a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (registered design a).br 1 (e.base 0) (e.base 1) ∧
          Separated (registered design a).ks 2 (e.base 0) (e.base 2) ∧
          Verified (design a) (e.base 0) (e.base 1) (e.base 2) := by
  obtain ⟨exc,size,good⟩ := WhirLookupRegistration.machine pr fuel attempts br ks mode ctx
    (registered design) q after link markers cfg hq
  have cost := WhirTopCircuit.numeric (WhirGkrCircuit.design (design WhirForkCache.fallback)) hq
  refine ⟨exc,size.trans (add_le_add le_rfl cost),?_⟩
  intro w out a p o pub prog st done old data i c aux P run
  obtain ⟨metadata,e,cross',term,zero,ok,l,r⟩ := good w out a p o done run
  exact ⟨metadata,e,cross',term,zero,ok,l,r,verified (design a) _ _ _ _ ok zero l r⟩

end
end FormalProof4FHE.HasteBoots.WhirGkrCircuit
