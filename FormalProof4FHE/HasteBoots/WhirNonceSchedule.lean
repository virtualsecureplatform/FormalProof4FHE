module
public import FormalProof4FHE.HasteBoots.WhirNonceOffsets

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNonceSchedule
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirSchedule (Block Schedule Phase Geometry build edge first second third)
open WhirProofLoop (Stage Output Word Proof challenges)
open WhirSharedSumcheck (State)
open WhirOodBinding (Root coverage)
open WhirTotalView (view)
open WhirNonceOffsets (advanced branch)
open WhirForkExecution (Passed split returned)
noncomputable section

abbrev Shape := Fin 4 × Fin 4 × Fin 4

def shape (p : Proof) : Shape :=
  (branch p.initial.msg.nonce,branch p.second.msg.nonce,branch p.third.msg.nonce)

variable {S R : Type} {q g b k d t : ℕ} (pr : Digest) (sc : Schedule S R q g)

def place (l : ℕ) (i : Shape) : Schedule S R q g :=
  let y := WhirNonceOffsets.next pr 0 2 106 l i.1
  let z := WhirNonceOffsets.next pr 1 3 78 y i.2.1
  let endPos := WhirNonceOffsets.next pr 2 3 47 z i.2.2
  { sc with
    first := { sc.first with offset := l }
    second := { sc.second with offset := y }
    third := { sc.third with offset := z }
    last := { sc.last with offset := endPos } }

def PhaseInputs (round : ℕ) (geo : Geometry b k d t g) (ph : Phase S R q b k d)
    (u : World) (s : State K) (pre : Input) (word : Word b k)
    (step : S → OracleMachine.Command S R) (start : S)
    (stage : Stage k) (out : Output k) (target : Root d) :=
  let e := edge pr round geo ph
  let v := WhirViewMachine.ticketView round u e pre stage out
  let ticket := WhirProofLoop.chosen round q e pre stage out word v
  ph.init pre (view pr pre ph.prior u) = (word,s) ∧
  ph.dst ticket.pre v = target ∧
  coverage step start q ph.dst ph.pick t ticket u

open WhirSharedPath (Instance initialState sourceWord)
open WhirBatchBridge (Data)
open WhirProofLoop (Proof)
open WhirProofRounds (attempt)
open WhirMultiProof (Cache extWord)
open WhirContinuation (Trace one two three endInput)
open WhirMerkleCache (cache)
open WhirSharedMachine (shared)
open WhirFoldTransfer (covered)

variable
    (fuel : ℕ) (inst : Instance) (data : Data) (beta eta : K) (pre : Input) (p : Proof)
    (tab : WhirGroupSlots.Table)
    (step : S → OracleMachine.Command S R) (start : S) (u : World) (old : Cache)

def Steps (tr : Trace) :=
  let aux := WhirFinalPath.Setup.build q (build pr sc)
  let x := tr.first
  let y := tr.second
  let z := tr.third
  let ctx := inst.commitments.ctx
  let frozen := cache step start q u
  let w1 := extWord ctx 1 frozen p.initial.msg.nextRoot 13 3
  let w2 := extWord ctx 2 frozen p.second.msg.nextRoot 12 3
  let w3 := extWord ctx 3 frozen p.third.msg.nextRoot 13 1
  PhaseInputs pr 0 (first sc) sc.first u (initialState inst data beta eta) pre (sourceWord inst old eta)
    step start p.initial x (aux.second.src w1) ∧
  PhaseInputs pr 1 (second sc) sc.second u (one aux inst data beta eta p x) x.reply.post w1
    step start p.second y (aux.third.src w2) ∧
  PhaseInputs pr 2 (third sc) sc.third u (two aux inst data beta eta p x y) y.reply.post w2
    step start p.third z (aux.last.src w3) ∧
  sc.last.init z.reply.post (view pr z.reply.post sc.last.prior u) =
    (w3,three aux inst data beta eta p x y z) ∧
  covered step start q sc.pick 34 (attempt u (endInput pr z tr.last)
    p.final ctx p.third.msg.nextRoot frozen (challenges tr.last)) u

theorem recover {tr : Trace}
    (ok : (OracleProgram.run (WhirContinuation.program (WhirFinalPath.Setup.build q (build pr sc))
      fuel inst data beta eta pre p tab) (shared u)).run.1 = some tr)
    (seen : Steps pr (place pr sc pre.length (shape p)) inst data beta eta pre p step start u old tr) :
    WhirSchedule.Steps pr (place pr sc pre.length (shape p))
      inst data beta eta pre p step start u old tr := by
  let aux := WhirFinalPath.Setup.build q (build pr sc)
  let prog := WhirContinuation.program aux fuel inst data beta eta pre p tab
  have pass : Passed u (OracleProgram.run prog (shared u)).run.2 prog tr :=
    ⟨ok,List.Sublist.refl _⟩
  obtain ⟨x,hx,rest⟩ := split pass
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨last,_,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have xlen := advanced 0 hx
  have ylen := advanced 1 hy
  have zlen := advanced 2 hz
  rw [xlen] at ylen
  rw [ylen] at zlen
  obtain ⟨⟨a,l1,c1⟩,⟨b,l2,c2⟩,⟨c,l3,c3⟩,init,cover⟩ := seen
  exact ⟨⟨⟨rfl,a⟩,l1,c1⟩,⟨⟨xlen.symm,b⟩,l2,c2⟩,⟨⟨ylen.symm,c⟩,l3,c3⟩,
    ⟨zlen.symm,init⟩,cover⟩
open WhirOodBinding (Auxiliary)

theorem program_congr (a b : Auxiliary S R q g)
    (p0 : a.first.profile = b.first.profile) (p1 : a.second.profile = b.second.profile)
    (p2 : a.third.profile = b.third.profile) (p3 : a.last.profile = b.last.profile)
    (w0 : a.first.w = b.first.w) (w1 : a.second.w = b.second.w)
    (w2 : a.third.w = b.third.w) (w3 : a.last.w = b.last.w) :
    WhirContinuation.program a fuel inst data beta eta pre p tab =
    WhirContinuation.program b fuel inst data beta eta pre p tab := by
  have h1 (x : Output 3) : WhirProofLoop.responseAt q a.second x p.secondPath =
      WhirProofLoop.responseAt q b.second x p.secondPath := by
    funext i
    simp only [WhirProofLoop.responseAt,w1]
  have h2 (x : Output 3) : WhirProofLoop.responseAt q a.third x p.thirdPath =
      WhirProofLoop.responseAt q b.third x p.thirdPath := by
    funext i
    simp only [WhirProofLoop.responseAt,w2]
  simp only [WhirContinuation.program,WhirProofLoop.roundProgram,WhirContinuation.finalWeights,
    three,two,one,WhirProofLoop.saved,WhirProofLoop.shift,WhirProofLoop.startResponse,
    h1,h2,p0,p1,p2,p3,w0,w1,w2,w3]


/-- Only the proof readers change when the three nonce widths are selected. -/
theorem same_program (l : ℕ) (i : Shape) :
    WhirContinuation.program (WhirFinalPath.Setup.build q (build pr (place pr sc l i)))
      fuel inst data beta eta pre p tab =
    WhirContinuation.program (WhirFinalPath.Setup.build q (build pr sc))
      fuel inst data beta eta pre p tab := by
  apply program_congr
  · exact (rfl : pr = pr)
  · exact (rfl : pr = pr)
  · exact (rfl : pr = pr)
  · exact (rfl : pr = pr)
  · exact (rfl : sc.w = sc.w)
  · exact (rfl : sc.w * sc.w = sc.w * sc.w)
  · exact (rfl : (third sc).w = (third sc).w)
  · exact (rfl : (WhirSchedule.last sc).w = (WhirSchedule.last sc).w)

theorem same_check (l : ℕ) (i : Shape) :
    WhirContinuation.check (WhirFinalPath.Setup.build q (build pr (place pr sc l i)))
      fuel inst data beta eta pre p tab =
    WhirContinuation.check (WhirFinalPath.Setup.build q (build pr sc))
      fuel inst data beta eta pre p tab := by
  unfold WhirContinuation.check
  rw [same_program]

theorem frame_congr (P : WhirEtaBase.Packet) (a b : WhirOodBinding.Config 15 2 13 106 g)
    (h : a.w = b.w) : P.frame a = P.frame b := by
  cases a
  cases b
  dsimp at h
  subst_vars
  rfl

theorem same_frame (l : ℕ) (i : Shape) (P : WhirEtaBase.Packet) :
    P.frame (WhirFinalPath.Setup.build q (build pr (place pr sc l i))).first.toConfig =
    P.frame (WhirFinalPath.Setup.build q (build pr sc)).first.toConfig := by
  apply frame_congr
  exact (rfl : sc.w = sc.w)


end
noncomputable section
open MeasureTheory
open WhirLiftFreeze (Source cost Result)
open WhirLookupRegistration (Setup)
variable {br ks : WhirLookupRegistration.Setup} {n m k gl gr rl rr h t b f : ℕ}
open WhirLiftTerminal (Stage jobs Sound)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (Link design Seen)
open WhirGkrLink (Checked)
open WhirGkrCircuit (registered Verified)
open WhirGkrTerminal (Valid)
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history shared)
open WhirForkExecution (Check)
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
    (sc : Schedule (Machine k) (Option (WhirForkVerifier.Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ 64 * (WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) + WhirAnswerCache.cost q) ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : WhirForkVerifier.Output k),
        let pub := publicData ctx (registered (design (jobs stages)))
        let after := fun a p (o : WhirForkVerifier.Output k) =>
          let data := stage pub a p o.batch o.lin o.fold
          WhirContinuation.check (WhirFinalPath.Setup.build q (build pr sc)) fuel (inst pub a p data o.beta)
            data o.beta o.eta o.post p.proof o.table
        let prog := pipeline pr pub (WhirMultiplicity.prepare (registered (design (jobs stages))) (WhirLookupRegistration.before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))
        (history machineStep q prog w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep prog q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered (design (jobs stages)) a)
        let aux := WhirFinalPath.Setup.build q (build pr sc)
        let P := pack i old d o.beta
        (∀ tr, (OracleProgram.run (WhirContinuation.program aux fuel i d o.beta o.eta o.post
          p.proof o.table) (shared w)).run.1 = some tr →
          Steps pr (place pr sc o.post.length (shape p.proof)) i d o.beta o.eta o.post p.proof machineStep prog w old tr) →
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
  let pub := publicData ctx (registered (design (jobs stages)))
  let prelude := WhirMultiplicity.prepare (registered (design (jobs stages)))
    (WhirLookupRegistration.before pr fuel attempts br ks mode)
  let l := WhirNonceOffsets.initial pr pub
  choose exc sz good using fun i : Shape => WhirSchedule.machine pr fuel attempts mode stages ctx q
    left right link (place pr sc l i) hq
  refine ⟨⋃ i, exc i,(measure_iUnion_fintype_le _ _).trans ?_,?_⟩
  · have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => sz i)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card Shape = 64 by simp [Shape],
      Nat.cast_ofNat] using sum
  intro w out a p o pub' after prog machineStep done old d i c aux P tracked
  obtain ⟨_,pass,_⟩ := WhirForkVerifier.segment pr pub q prelude fuel after w a p o done
  have len : o.post.length = l := WhirNonceOffsets.start pr pub machineStep prog q pass
  have safe : w ∉ exc (shape p.proof) := fun h => out (Set.mem_iUnion.mpr ⟨_,h⟩)
  have use := good (shape p.proof) w safe a p o
  have eq : (fun a' p' (o' : WhirForkVerifier.Output k) =>
      let data := stage pub a' p' o'.batch o'.lin o'.fold
      WhirContinuation.check (WhirFinalPath.Setup.build q (build pr (place pr sc l (shape p.proof))))
        fuel (inst pub a' p' data o'.beta) data o'.beta o'.eta o'.post p'.proof o'.table) = after := by
    funext a' p' o'
    exact same_check pr sc fuel _ _ _ _ _ _ _ _ _
  dsimp only at use
  rw [eq,same_frame] at use
  refine use done ?_
  intro tr ok
  rw [same_program] at ok
  have derived := recover pr sc fuel i d o.beta o.eta o.post p.proof o.table
    machineStep prog w old ok (tracked tr ok)
  rw [len] at derived
  exact derived
end
end FormalProof4FHE.HasteBoots.WhirNonceSchedule
