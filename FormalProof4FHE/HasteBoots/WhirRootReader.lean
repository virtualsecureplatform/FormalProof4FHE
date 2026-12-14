module
public import FormalProof4FHE.HasteBoots.WhirFirstMachine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRootReader
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMultiProof (Cache targets extWord)
open WhirOodBinding (Root Ticket coverage source)
open WhirDigestReads (On)
open WhirGateWire (tailBytes ordinal)
open WhirPriorScalars (View)
open WhirProofRounds (key Message)
open WhirProofLoop (Stage Output Word after chosen)
open WhirSchedule (Geometry)
open WhirGoldFour (K)
open WhirClassicalRounds (aux14)
open WhirFirstMachine (Readers firstSize secondSize thirdSize install)
open WhirJointQueries (Log)
open WhirFoldTransfer (Attempt)
open WhirDynamicSchedule (Schedule build first second third last loc1 loc2)
open WhirNonceLocator (constant)
open WhirDynamicPlan (Phase edge)
open WhirCarrySchedule (assemble Exposure)
open WhirViewMachine (ticketView)
open WhirForkPath (Public)
noncomputable section

def digest (xs : Input) : Digest :=
  fun i => ((tailBytes 64 xs)[i.val]?).getD 0

theorem digest_eq (round : ℕ) (m : Message) (pre : Input) :
    digest (key round m pre) = m.nextRoot := by
  have eq := WhirGateWire.payload pre (utf8 "WHIR round root v1")
    (ordinal (round+1)) (List.ofFn m.nextRoot)
  rw [List.length_ofFn] at eq
  funext i
  rw [digest,key,eq,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

variable {S R : Type} {q g b k d t r N n m : ℕ}
    (ctx : Digest) (round : ℕ) (geo : Geometry b k d t g)

abbrev Read (r : ℕ) := Input → View r → Cache

def dest (read : Read r) (xs : Input) (v : View r) : Root (d+k) :=
  source geo.cert geo.limit geo.half (geo.params.2.1.trans (by decide)) geo.params.1
    (extWord ctx (round+1) (read xs v) (digest xs) b k)

theorem word (final sample : Cache) (root : Digest) (b k : ℕ)
    (agree : On final sample (targets final root b)) :
    extWord ctx round sample root b k = extWord ctx round final root b k := by
  funext i j
  unfold extWord
  rw [WhirDigestReads.word_eq _ _ agree i]

theorem linked (read : Read r) (final : Cache) (msg : Message) (pre : Input) (v : View r)
    (agree : On final (read (key round msg pre) v) (targets final msg.nextRoot b)) :
    dest ctx round geo read (key round msg pre) v =
      source geo.cert geo.limit geo.half (geo.params.2.1.trans (by decide)) geo.params.1
        (extWord ctx (round+1) final msg.nextRoot b k) := by
  rw [dest,digest_eq,word ctx _ _ _ _ _ _ agree]

structure Inputs (S R : Type) (q g k : ℕ) where
  w : K
  half : w^(2^16) = -1
  grind : g = 17 ∨ g = 18
  initial : WhirFirstReader.Reader k
  first : Read (firstSize k)
  second : Read (secondSize k)
  third : Read (thirdSize k)
  pick0 : Fin (q+1) → Log (S ⊕ R) → Ticket (firstSize k) 15 2
  pick1 : Fin (q+1) → Log (S ⊕ R) → Ticket (secondSize k) 13 3
  pick2 : Fin (q+1) → Log (S ⊕ R) → Ticket (thirdSize k) 12 3
  pick3 : Fin (q+1) → Log (S ⊕ R) → Attempt 13 1

variable (a : Inputs S R q g k)

def geo1 : Geometry 13 3 10 78 g :=
  ⟨_,aux14 (1 : Fin 4),WhirFoldTransfer.scheduled 1,WhirOrdinary.all_checked.2.2.2.2 (1 : Fin 4),
    by decide +kernel,_,WhirFinalPath.square 15 _ a.half,a.grind⟩
def geo2 : Geometry 12 3 7 47 g :=
  ⟨_,aux14 (2 : Fin 4),WhirFoldTransfer.scheduled 2,WhirOrdinary.all_checked.2.2.2.2 (2 : Fin 4),
    by decide +kernel,_,WhirFinalPath.square 14 _ (geo1 a).half,a.grind⟩
def geo3 : Geometry 13 1 6 34 g :=
  ⟨_,aux14 (3 : Fin 4),WhirFoldTransfer.scheduled 3,WhirOrdinary.all_checked.2.2.2.2 (3 : Fin 4),
    by decide +kernel,_,WhirFinalPath.square 13 _ (geo2 a).half,a.grind⟩

def readers : Readers S R q g k :=
  ⟨a.w,a.half,a.grind,a.initial,⟨dest ctx 0 (geo1 a) a.first,a.pick0⟩,
    ⟨dest ctx 1 (geo2 a) a.second,a.pick1⟩,⟨dest ctx 2 (geo3 a) a.third,a.pick2⟩,a.pick3⟩

variable [NeZero k] (pr : Digest) (pub : Public n m k) (l : ℕ)

def schedule := assemble pr l (install pr pub (readers pub.ctx a))

open WhirSharedPath (Instance sourceWord)
open WhirProofLoop (Proof challenges)
open WhirProofRounds (attempt)
open WhirContinuation (Trace endInput)
open WhirMerkleCache (cache)
open WhirFoldTransfer (covered)

def AtRound {b j d t : ℕ} (e : WhirOodBinding.Edge S R q b j d t g)
    (u : World) (pre : Input) (src : Word b j) (step : S → OracleMachine.Command S R)
    (start : S) (stage : Stage j) (out : Output j) (read : Read e.r) (depth : ℕ) :=
  let v := ticketView round u e pre stage out
  let ticket := chosen round q e pre stage out src v
  let final := cache step start q u
  On final (read ticket.pre v) (targets final stage.msg.nextRoot depth) ∧
    coverage step start q e.dst e.pick t ticket u

variable (inst : Instance) (eta : K) (pre : Input) (p : Proof)
    (step : S → OracleMachine.Command S R) (start : S) (u : World) (old : Cache)

def Steps (tr : Trace) :=
  let sc := schedule a pr pub l
  let aux := WhirFinalPath.Setup.build q (build pr l sc)
  let x := tr.first
  let y := tr.second
  let z := tr.third
  let ctx := inst.commitments.ctx
  let frozen := cache step start q u
  let w1 := extWord ctx 1 frozen p.initial.msg.nextRoot 13 3
  let w2 := extWord ctx 2 frozen p.second.msg.nextRoot 12 3
  AtRound 0 aux.first u pre (sourceWord inst old eta) step start p.initial x a.first 13 ∧
  AtRound 1 aux.second u x.reply.post w1 step start p.second y a.second 12 ∧
  AtRound 2 aux.third u y.reply.post w2 step start p.third z a.third 13 ∧
  covered step start q sc.pick 34 (attempt u (endInput pr z tr.last)
    p.final ctx p.third.msg.nextRoot frozen (challenges tr.last)) u

theorem recover (eq : inst.commitments.ctx = pub.ctx) {tr : Trace}
    (seen : Steps a pr pub l inst eta pre p step start u old tr) :
    WhirFirstMachine.Steps pr l (schedule a pr pub l) inst eta pre p step start u old tr := by
  let aux := WhirFinalPath.Setup.build q (build pr l (schedule a pr pub l))
  let final := cache step start q u
  obtain ⟨⟨x,cx⟩,⟨y,cy⟩,⟨z,cz⟩,last⟩ := seen
  refine ⟨⟨?_,cx⟩,⟨?_,cy⟩,⟨?_,cz⟩,last⟩
  · rw [eq]
    exact linked pub.ctx 0 (geo1 a) a.first final p.initial.msg (after pre tr.first)
      (ticketView 0 u aux.first pre p.initial tr.first) x
  · have hit := linked pub.ctx 1 (geo2 a) a.second final p.second.msg
      (after tr.first.reply.post tr.second)
      (ticketView 1 u aux.second tr.first.reply.post p.second tr.second) y
    rw [eq]
    exact hit
  · have hit := linked pub.ctx 2 (geo3 a) a.third final p.third.msg
      (after tr.second.reply.post tr.third)
      (ticketView 2 u aux.third tr.second.reply.post p.third tr.third) z
    rw [eq]
    exact hit

end
noncomputable section
open MeasureTheory
open WhirCarrySchedule (assemble)
open WhirTotalView (view)
open WhirMerkleCache (cache)
open WhirInitialReplay (prior)
open WhirDigestReads (On)
open WhirFirstReader (required)
open WhirDynamicSchedule (build)
open WhirSharedMachine (shared)
open WhirTotalView (bad)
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

variable {index g : ℕ} (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (stages : WhirAuxFork.Parent → WhirLiftTerminal.Stage br ks n m k)
variable (ctx : Digest)
variable [NeZero k] (q : ℕ)
theorem machine (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)
    (link : Link pr fuel attempts mode (jobs stages))
    (r : Inputs (Machine k) (Option (WhirForkVerifier.Result k)) q g k) (hq : q ≤ 2^128) :
    let l := WhirNonceOffsets.initial pr (publicData ctx (registered (design (jobs stages))))
    let choices := install pr (publicData ctx (registered (design (jobs stages)))) (readers ctx r)
    let sc := assemble pr l choices
    let cfg := build pr l sc
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) + WhirFirstCache.cost q ∧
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
        On (cache machineStep prog q w)
          (r.initial o.preEta (view pr o.preEta (prior pr pub) w))
          (required pr o.preEta i old) →
        (∀ tr, (OracleProgram.run (WhirContinuation.program aux fuel i d o.beta o.eta o.post
          p.proof o.table) (shared w)).run.1 = some tr →
          Steps r pr pub l i o.eta o.post p.proof machineStep prog w old tr) →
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
  obtain ⟨exc,sz,h⟩ := WhirFirstMachine.machine pr fuel attempts mode stages ctx q left right link
    (readers ctx r) hq
  refine ⟨exc,sz,?_⟩
  intro w out a p o pub after prog machineStep done old d i c aux P seen tracked
  apply h w out a p o done seen
  intro tr ok
  exact recover r pr pub (WhirNonceOffsets.initial pr pub) i o.eta o.post p.proof
    machineStep prog w old rfl (tracked tr ok)

end
end FormalProof4FHE.HasteBoots.WhirRootReader
