module
public import FormalProof4FHE.HasteBoots.WhirLiftFreeze

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirContinuation
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history shared)
open WhirForkExecution (Check Passed next split returned)
open WhirProofProgram (Base prepare base)
open WhirProofRounds (Final Opening authenticate finish attempt)
open WhirProofLoop (Proof Record Stage Output Prefix Inputs advance execute roundProgram
  startResponse responseAt challenges post shift node saved)
open WhirOodBinding (Auxiliary Node)
open WhirSharedPath (Instance initialState sourceWord)
open WhirBatchBridge (Data)
open WhirInstanceFrame (weights)
open WhirMultiProof (Cache extWord)
open WhirPriorScalars (View)
open WhirAuthenticatedChain (Slot snapshot)
open WhirFinalWeights (rebuild)
open WhirFoldTransfer (covered)
open WhirPublicRounds (Poly)
open WhirSharedSumcheck (State)
noncomputable section

structure Trace where
  first : Output 2
  second : Output 3
  third : Output 3
  last : Record 1

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)
    (fuel : ℕ) (inst : Instance) (data : Data) (beta eta : K) (pre : Input) (p : Proof)

def one (x : Output 2) :=
  (shift q aux.first (initialState inst data beta eta) p.initial x
    (startResponse q aux eta p.firstPath x)).next x.reply.gamma

def two (x : Output 2) (y : Output 3) :=
  (shift q aux.second (one aux inst data beta eta p x) p.second y
    (responseAt q aux.second y p.secondPath)).next y.reply.gamma

def three (x : Output 2) (y z : Output 3) :=
  (shift q aux.third (two aux inst data beta eta p x y) p.third z
    (responseAt q aux.third z p.thirdPath)).next z.reply.gamma

def finalWeights (x : Output 2) (y z : Output 3) (last : Record 1) :=
  let a := saved q aux.first (initialState inst data beta eta) p.initial x
    (startResponse q aux eta p.firstPath x)
  let b := saved q aux.second (one aux inst data beta eta p x) p.second y
    (responseAt q aux.second y p.secondPath)
  let c := saved q aux.third (two aux inst data beta eta p x y) p.third z
    (responseAt q aux.third z p.thirdPath)
  rebuild (List.ofFn (challenges x.trace) ++ List.ofFn (challenges y.trace) ++
    List.ofFn (challenges z.trace) ++ List.ofFn (challenges last)) (weights data beta) a b c

def endInput (pr : Digest) (z : Output 3) (last : Record 1) : Transcript :=
  ⟨post 1 last z.reply.post,pr⟩

variable (tab : WhirGroupSlots.Table)

def program : Check Trace :=
  next (roundProgram 0 fuel q aux.first (initialState inst data beta eta) pre p.initial
    (fun js => base inst.groups inst.commitments inst.maskRoot tab js p.firstPath)) fun x =>
  next (roundProgram 1 fuel q aux.second (one aux inst data beta eta p x) x.reply.post p.second
    (fun js => authenticate inst.commitments.ctx p.initial.msg.nextRoot 1 13 js p.secondPath)) fun y =>
  next (roundProgram 2 fuel q aux.third (two aux inst data beta eta p x y) y.reply.post p.third
    (fun js => authenticate inst.commitments.ctx p.second.msg.nextRoot 2 12 js p.thirdPath)) fun z =>
  let state := three aux inst data beta eta p x y z
  next (execute aux.last.profile 3 fuel 1 p.terminal 0 z.reply.post state.sigma) fun last =>
  next (finish (endInput aux.last.profile z last) p.final inst.commitments.ctx p.third.msg.nextRoot
    g aux.last.w (challenges last) (finalWeights aux inst data beta eta p x y z last)
    (advance 1 p.terminal last state).sigma) fun _ =>
  .pure (some ⟨x,y,z,last⟩)

variable (step : S → OracleMachine.Command S R) (start : S) (slots : Fin 8 → Slot S R)
    (u : World) (old : Cache)

def Links (tr : Trace) :=
  let x := tr.first
  let y := tr.second
  let z := tr.third
  let ctx := inst.commitments.ctx
  ∃ (v : View aux.first.r) (v' : View aux.second.r) (v'' : View aux.third.r)
    (i j k : Fin 8) (c1 c2 c3 : Cache),
  let root1 := p.initial.msg.nextRoot
  let root2 := p.second.msg.nextRoot
  let root3 := p.third.msg.nextRoot
  let w1 := extWord ctx 1 c1 root1 13 3
  let w2 := extWord ctx 2 c2 root2 12 3
  let w3 := extWord ctx 3 c3 root3 13 1
  snapshot step start q (slots i) u = ⟨ctx,root1,c1,13⟩ ∧
  snapshot step start q (slots j) u = ⟨ctx,root2,c2,12⟩ ∧
  snapshot step start q (slots k) u = ⟨ctx,root3,c3,13⟩ ∧
  aux.first.dst (WhirProofRounds.key 0 p.initial.msg (WhirProofLoop.after pre x)) v =
    aux.second.src w1 ∧
  aux.second.dst (WhirProofRounds.key 1 p.second.msg (WhirProofLoop.after x.reply.post y)) v' =
    aux.third.src w2 ∧
  aux.third.dst (WhirProofRounds.key 2 p.third.msg (WhirProofLoop.after y.reply.post z)) v'' =
    aux.last.src w3 ∧
  Prefix 0 u step start q aux.first (initialState inst data beta eta) pre p.initial x
    (sourceWord inst old eta) v (startResponse q aux eta p.firstPath x) ∧
  Prefix 1 u step start q aux.second (one aux inst data beta eta p x) x.reply.post p.second y
    w1 v' (responseAt q aux.second y p.secondPath) ∧
  Prefix 2 u step start q aux.third (two aux inst data beta eta p x y) y.reply.post p.third z
    w2 v'' (responseAt q aux.third z p.thirdPath) ∧
  Inputs 3 aux.last u w3 p.terminal tr.last z.reply.post
    (three aux inst data beta eta p x y z) ∧
  covered step start q aux.pick 34 (attempt u (endInput aux.last.profile z tr.last)
    p.final ctx root3 c3 (challenges tr.last)) u

open WhirMerkleCache (cache cut exists_cut)

def marker (ctx : Digest) (get : R → Digest) (depth : ℕ) (pos : 0 < depth)
    (le : depth ≤ 15) : Slot S R where
  stop _ _ := False
  ctx _ := ctx
  commit h := Sum.elim (fun _ => ctx) get h.1
  depth := depth
  pos := pos
  size := le

theorem marked {r : R} (done : (history step q start u).1 = .inr r)
    (ctx : Digest) (get : R → Digest) (depth : ℕ) (pos : 0 < depth) (le : depth ≤ 15) :
    snapshot step start q (marker ctx get depth pos le) u =
      ⟨ctx,get r,cache step start q u,depth⟩ := by
  have eq (stop : ℕ → ((S ⊕ R) × List Observation) → Prop) (never : ∀ i h, ¬ stop i h) :
      cut step start stop q u = q := by
    classical
    exact (Nat.find_spec (exists_cut step start stop q u)).resolve_right (never _ _)
  rw [snapshot,eq (marker ctx get depth pos le).stop (fun _ _ h => h)]
  simp only [marker,done,Sum.elim_inr]

def Reads (tr : Trace) :=
  let x := tr.first
  let y := tr.second
  let z := tr.third
  let ctx := inst.commitments.ctx
  ∃ (v : View aux.first.r) (v' : View aux.second.r) (v'' : View aux.third.r),
  let frozen := cache step start q u
  let root1 := p.initial.msg.nextRoot
  let root2 := p.second.msg.nextRoot
  let root3 := p.third.msg.nextRoot
  let w1 := extWord ctx 1 frozen root1 13 3
  let w2 := extWord ctx 2 frozen root2 12 3
  let w3 := extWord ctx 3 frozen root3 13 1
  aux.first.dst (WhirProofRounds.key 0 p.initial.msg (WhirProofLoop.after pre x)) v =
    aux.second.src w1 ∧
  aux.second.dst (WhirProofRounds.key 1 p.second.msg (WhirProofLoop.after x.reply.post y)) v' =
    aux.third.src w2 ∧
  aux.third.dst (WhirProofRounds.key 2 p.third.msg (WhirProofLoop.after y.reply.post z)) v'' =
    aux.last.src w3 ∧
  Prefix 0 u step start q aux.first (initialState inst data beta eta) pre p.initial x
    (sourceWord inst old eta) v (startResponse q aux eta p.firstPath x) ∧
  Prefix 1 u step start q aux.second (one aux inst data beta eta p x) x.reply.post p.second y
    w1 v' (responseAt q aux.second y p.secondPath) ∧
  Prefix 2 u step start q aux.third (two aux inst data beta eta p x y) y.reply.post p.third z
    w2 v'' (responseAt q aux.third z p.thirdPath) ∧
  Inputs 3 aux.last u w3 p.terminal tr.last z.reply.post
    (three aux inst data beta eta p x y z) ∧
  covered step start q aux.pick 34 (attempt u (endInput aux.last.profile z tr.last)
    p.final ctx root3 frozen (challenges tr.last)) u

theorem run {tr : Trace}
    (setup : Passed u (history step q start u).2
      (prepare inst.groups inst.commitments p.firstPath.paths.length) tab)
    (ok : Passed u (history step q start u).2 (program aux fuel inst data beta eta pre p tab) tr)
    (link : Links aux inst data beta eta pre p step start slots u old tr) :
    WhirFinalPath.Run step start q slots u aux inst old data beta eta := by
  obtain ⟨x,hx,rest⟩ := split ok
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨last,hl,rest⟩ := split rest
  obtain ⟨_,done,ret⟩ := split rest
  have eq := returned ret
  subst tr
  obtain ⟨v,v',v'',i,j,k,c1,c2,c3,mark1,mark2,mark3,a,b,c,px,py,pz,pl,cover⟩ := link
  let n1 := node 0 q aux.first (initialState inst data beta eta) pre p.initial x v
    (startResponse q aux eta p.firstPath x)
  let n2 := node 1 q aux.second n1.state x.reply.post p.second y v'
    (responseAt q aux.second y p.secondPath)
  let n3 := node 2 q aux.third n2.state y.reply.post p.third z v''
    (responseAt q aux.third z p.thirdPath)
  have h1 := WhirProofLoop.initial fuel u step start q pre aux inst old data beta eta
    p.initial x p.firstPath tab v setup hx px
  have h2 := WhirProofLoop.middle 1 fuel u step start q aux.second x.reply.post p.second y c1
    slots p.secondPath inst.commitments.ctx p.initial.msg.nextRoot n1 v' mark1 a hy py
  have h3 := WhirProofLoop.middle 2 fuel u step start q aux.third y.reply.post p.third z c2
    slots p.thirdPath inst.commitments.ctx p.second.msg.nextRoot n2 v'' mark2 b hz pz
  refine ⟨n1,n2,n3,_,_,_,_,_,_,h1,h2,h3,?_⟩
  exact WhirProofRounds.last step start q slots u aux n3 (advance 1 p.terminal last n3.state)
    (endInput aux.last.profile z last) p.final inst.commitments.ctx p.third.msg.nextRoot c3
    (challenges last) (weights data beta) _ _ _ _ _ _ mark3 c
    (WhirProofLoop.block_ok 3 fuel _ _ _ hl pl) cover done

def check : Check Unit := next (program aux fuel inst data beta eta pre p tab) fun _ => .pure (some ())

def Tracked :=
  ∀ tr, (OracleProgram.run (program aux fuel inst data beta eta pre p tab) (shared u)).run.1 = some tr →
    Links aux inst data beta eta pre p step start slots u old tr

theorem checked
    (setup : Passed u (history step q start u).2
      (prepare inst.groups inst.commitments p.firstPath.paths.length) tab)
    (ok : Passed u (history step q start u).2 (check aux fuel inst data beta eta pre p tab) ())
    (tracked : Tracked aux fuel inst data beta eta pre p tab step start slots u old) :
    WhirFinalPath.Run step start q slots u aux inst old data beta eta := by
  obtain ⟨tr,ht,_⟩ := split ok
  exact run aux fuel inst data beta eta pre p tab step start slots u old setup ht (tracked _ ht.1)

end
noncomputable section
open MeasureTheory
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
def rootAt (p : Proof) (i : Fin 8) :=
  if i = 0 then p.initial.msg.nextRoot else if i = 1 then p.second.msg.nextRoot
  else p.third.msg.nextRoot

def markers (i : Fin 8) : Slot (Machine k) (Option (WhirForkVerifier.Result k)) :=
  marker ctx (fun res => match res with
    | none => ctx
    | some (_,p,_) => rootAt p.proof i)
    (if i = 1 then 12 else 13) (by split <;> decide) (by split <;> decide)

theorem machine (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)
    (link : Link pr fuel attempts mode (jobs stages))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (WhirForkVerifier.Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : WhirForkVerifier.Output k),
        let pub := publicData ctx (registered (design (jobs stages)))
        let after := fun a p (o : WhirForkVerifier.Output k) =>
          let data := stage pub a p o.batch o.lin o.fold
          check (WhirFinalPath.Setup.build q cfg) fuel (inst pub a p data o.beta)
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
        (∀ tr, (OracleProgram.run (WhirContinuation.program aux fuel i d o.beta o.eta o.post
          p.proof o.table) (shared w)).run.1 = some tr →
          Reads aux i d o.beta o.eta o.post p.proof machineStep prog w old tr) →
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
  let init := WhirLookupRegistration.before pr fuel attempts br ks mode
  let after := fun a p (o : WhirForkVerifier.Output k) =>
    let data := stage pub a p o.batch o.lin o.fold
    check (WhirFinalPath.Setup.build q cfg) fuel (inst pub a p data o.beta)
      data o.beta o.eta o.post p.proof o.table
  obtain ⟨exc,sz,good⟩ := WhirLiftFreeze.machine pr fuel attempts mode stages ctx q after
    left right (WhirTerminalMachine.of_link _ _ _ _ _ link) (markers (k := k) ctx) cfg hq
  refine ⟨exc,sz,?_⟩
  intro w out a p o pub' continuation prog machineStep done old d i c aux P tracked
  obtain ⟨_,prefixPass,pass⟩ := WhirForkVerifier.segment pr pub q (WhirMultiplicity.prepare (registered (design (jobs stages))) init)
    fuel after w a p o done
  obtain ⟨accepted⟩ := WhirForkVerifier.replay pr pub a p machineStep prog q prefixPass
  apply good w out a p o done
  apply Or.inl
  apply checked aux fuel i d o.beta o.eta o.post p.proof o.table machineStep prog
    (markers (k := k) ctx) w old accepted.prepared pass
  intro tr eq
  obtain ⟨v,v',v'',read⟩ := tracked tr eq
  let get := fun j (res : Option (WhirForkVerifier.Result k)) => match res with
    | none => ctx
    | some (_,pp,_) => rootAt pp.proof j
  let frozen := WhirMerkleCache.cache machineStep prog q w
  exact ⟨v,v',v'',0,1,2,frozen,frozen,frozen,
    marked machineStep prog w done ctx (get 0) 13 (by decide) (by decide),
    marked machineStep prog w done ctx (get 1) 12 (by decide) (by decide),
    marked machineStep prog w done ctx (get 2) 13 (by decide) (by decide),read⟩

end
end FormalProof4FHE.HasteBoots.WhirContinuation
