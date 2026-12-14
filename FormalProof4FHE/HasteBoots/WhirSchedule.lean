module
public import FormalProof4FHE.HasteBoots.WhirAnswerMachine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirSchedule
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirProofLoop (Word Stage Output Record post challenges execute roundProgram after)
open WhirForkExecution (Check Passed split returned sampled)
open WhirPriorScalars (Request View back)
open WhirOodBinding (Config Edge Root Ticket pointTag coverage)
open WhirFinalPath (Readers Links Setup configure link)
open WhirSharedSumcheck (State alphaTag)
open WhirRowReplay (stride)
open WhirAlphaPlan (width size)
open WhirClassicalRounds (Certificate aux14)
open WhirJointQueries (Log)
open WhirTotalView (view)
open WhirCosetEvaluation (inverses)
open WhirFoldTransfer (vertices Attempt)
open WhirBlockAccess (Layout)
noncomputable section

variable {S R : Type} {q b k d t g : ℕ} (pr : Digest) (round : ℕ)

def finish : ℕ → ℕ → ℕ → ℕ
  | 0,_,l => l
  | h+1,j,l => finish h (j+1) (l + width round j + stride pr alphaTag)

theorem length {w : World} {log : List Observation} {fuel h j : ℕ} {pre : Input}
    {sigma : K} {msg : Fin h → WhirPublicRounds.Poly} {out : Record h}
    (ok : Passed w log (execute pr round fuel h msg j pre sigma) out) :
    (post h out pre).length = finish pr round h j pre.length := by
  induction h generalizing j pre sigma with
  | zero => rfl
  | succ h ih =>
    rw [execute] at ok
    obtain ⟨x,hx,rest⟩ := split (WhirProofProgram.ensured w ok).2
    obtain ⟨xs,tail,ret⟩ := split rest
    obtain rfl := returned ret
    have len := (WhirGateLoop.receipt (sampled pr fuel hx)).1
    rw [List.length_append,size] at len
    simp only [post,Fin.cons_zero,Fin.tail_cons,ih tail,len,finish]

def position (k l : ℕ) :=
  finish pr round k 0 l +
    (17 + (utf8 "WHIR round root v1").length + ((WhirGateWire.ordinal (round+1)).length + 64))

structure Block (b k : ℕ) where
  offset : ℕ
  r : ℕ
  prior : Fin r → Request
  init : Input → View r → Word b k × State K

abbrev count (p : Block b k) := (k+p.r)+1

structure Phase (S R : Type) (q b k d : ℕ) extends Block b k where
  dst : Input → View (count toBlock) → Root d
  pick : Fin (q+1) → Log (S ⊕ R) → Ticket (count toBlock) b k

variable (p : Block b k)

def requests : Fin (count p) → Request :=
  Fin.cons ⟨pointTag,position pr round k p.offset⟩
    (Fin.append (WhirAlphaPlan.plan pr round k 0 p.offset) p.prior)

def idx (i : Fin k) : Fin (count p) := (Fin.castAdd p.r i).succ

theorem slots (i : Fin k) :
    requests pr round p (idx p i) = WhirAlphaPlan.plan pr round k 0 p.offset i := by
  simp only [requests,idx,Fin.cons_succ,Fin.append_left]

def initial (xs : Input) (v : View (count p)) :=
  p.init xs (fun i => v (Fin.natAdd k i).succ)

structure Geometry (b k d t g : ℕ) where
  agr : ℚ
  cert : Certificate (2^(b+k)) (2^(d+k)) agr
  params : WhirFoldTransfer.Params b k d t agr
  check : WhirOrdinary.Checked cert
  limit : cert.B ≤ 21
  w : K
  half : w^(2^(b+k-1)) = -1
  grind : g = 17 ∨ g = 18

variable (geo : Geometry b k d t g)

def readers : Readers b k d where
  profile := pr
  r := count p
  plan := requests pr round p
  read := fun key v =>
    let init := initial p (key.take p.offset) (back pr (requests pr round p) p.offset v)
    let src := WhirOodBinding.source geo.cert geo.limit geo.half
      (geo.params.2.1.trans (by decide)) geo.params.1 init.1
    WhirAlphaReader.scan pr round src key k p.offset (fun i => v (idx p i))
      (vertices (inverses geo.w k) init.1) [] init.2

def config : Config b k d t g :=
  configure (readers pr round p geo) geo.cert geo.params geo.check geo.limit geo.w geo.half geo.grind

def layout : Layout round (config pr round p geo) :=
  ⟨p.offset,idx p,slots pr round p,initial p⟩

variable (ph : Phase S R q b k d)

def links : Links S R q b k d where
  toReaders := readers pr round ph.toBlock geo
  dst := ph.dst
  pick := ph.pick
  shift := fun xs v =>
    let pos := position pr round k ph.offset
    let plan := requests pr round ph.toBlock
    let init := initial ph.toBlock (xs.take ph.offset) (back pr plan ph.offset v)
    let answers := WhirFoldAnswers.folded geo.w init.1 (fun i => v (idx ph.toBlock i))
    (ph.dst (xs.take pos) (back pr plan pos v),
      WhirShiftBytes.reconstruct round b t (config pr round ph.toBlock geo)
        (layout pr round ph.toBlock geo) (0 : Fin (count ph.toBlock)) xs v answers)

def edge : Edge S R q b k d t g :=
  link q (links pr round geo ph) geo.cert geo.params geo.check geo.limit geo.w geo.half geo.grind

theorem installed :
    let e := edge pr round geo ph
    let a := layout pr round ph.toBlock geo
    (links pr round geo ph).shift =
      WhirShiftMachine.build round e a (0 : Fin (count ph.toBlock)) (WhirFoldAnswers.answers round e a) := by
  rfl

variable (u : World) (s : State K) (pre : Input) (word : Word b k)

def Started :=
  p.offset = pre.length ∧ p.init pre (view pr pre p.prior u) = (word,s)

theorem start_ok (h : Started pr p u s pre word) :
    initial p pre (view pr pre (requests pr round p) u) = (word,s) := by
  have eq : (fun i => view pr pre (requests pr round p) u (Fin.natAdd k i).succ) =
      view pr pre p.prior u := by
    funext i
    have slot : requests pr round p (Fin.natAdd k i).succ = p.prior i := by
      simp only [requests,Fin.cons_succ,Fin.append_right]
    exact congrArg (fun x => view pr pre (fun _ : Fin 1 => x) u 0) slot
  rw [initial,eq]
  exact h.2

theorem seed (h : Started pr p u s pre word) :
    WhirViewMachine.Seed round (config pr round p geo) u pre word s :=
  ⟨layout pr round p geo,h.1,rfl,rfl,rfl,start_ok pr round p u s pre word h⟩

variable (step : S → OracleMachine.Command S R) (start : S)
    (stage : Stage k) (out : Output k) (target : Root d)

def Inputs :=
  let e := edge pr round geo ph
  let v := WhirViewMachine.ticketView round u e pre stage out
  let ticket := WhirProofLoop.chosen round q e pre stage out word v
  Started pr ph.toBlock u s pre word ∧
  ph.dst ticket.pre v = target ∧
  coverage step start q ph.dst ph.pick t ticket u

theorem wiring {fuel : ℕ} {log : List Observation} {opening : List ℕ → Check Unit}
    (ok : Passed u log (roundProgram round fuel q (edge pr round geo ph) s pre stage opening) out)
    (h : Inputs pr round geo ph u s pre word step start stage out target) :
    WhirAnswerMachine.Wiring round u step start (edge pr round geo ph)
      (links pr round geo ph).shift s pre stage out word target := by
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨reply,_,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨init,link,cover⟩ := h
  refine ⟨layout pr round ph.toBlock geo,(0 : Fin (count ph.toBlock)),init.1,rfl,rfl,rfl,
    start_ok pr round ph.toBlock u s pre word init,?_,installed pr round geo ph,link,cover⟩
  change (⟨pointTag,position pr round k ph.offset⟩ : Request) =
    ⟨pointTag,(WhirProofRounds.key round stage.msg (post k xs pre)).length⟩
  have sz := length pr round (fuel := fuel) (msg := stage.checks) (j := 0) (sigma := s.sigma)
    (w := u) (log := log) (pre := pre) (out := xs) hx
  simp only [WhirProofRounds.key,List.length_append,TranscriptFrame.encode_length,
    List.length_ofFn,sz,position,show ph.offset = pre.length from init.1]

structure Schedule (S R : Type) (q g : ℕ) where
  w : K
  half : w^(2^16) = -1
  grind : g = 17 ∨ g = 18
  first : Phase S R q 15 2 13
  second : Phase S R q 13 3 10
  third : Phase S R q 12 3 7
  last : Block 13 1
  pick : Fin (q+1) → Log (S ⊕ R) → Attempt 13 1

variable (sc : Schedule S R q g)

def first : Geometry 15 2 13 106 g :=
  ⟨_,aux14 (0 : Fin 4),WhirFoldTransfer.scheduled 0,WhirOrdinary.all_checked.2.2.2.2 (0 : Fin 4),
    by decide +kernel,_,sc.half,sc.grind⟩

def second : Geometry 13 3 10 78 g :=
  ⟨_,aux14 (1 : Fin 4),WhirFoldTransfer.scheduled 1,WhirOrdinary.all_checked.2.2.2.2 (1 : Fin 4),
    by decide +kernel,_,WhirFinalPath.square 15 _ sc.half,sc.grind⟩

def third : Geometry 12 3 7 47 g :=
  ⟨_,aux14 (2 : Fin 4),WhirFoldTransfer.scheduled 2,WhirOrdinary.all_checked.2.2.2.2 (2 : Fin 4),
    by decide +kernel,_,WhirFinalPath.square 14 _ (second sc).half,sc.grind⟩

def last : Geometry 13 1 6 34 g :=
  ⟨_,aux14 (3 : Fin 4),WhirFoldTransfer.scheduled 3,WhirOrdinary.all_checked.2.2.2.2 (3 : Fin 4),
    by decide +kernel,_,WhirFinalPath.square 13 _ (third sc).half,sc.grind⟩

def build : Setup S R q g :=
  ⟨sc.w,sc.half,sc.grind,links pr 0 (first sc) sc.first,
    links pr 1 (second sc) sc.second,links pr 2 (third sc) sc.third,
    readers pr 3 sc.last (last sc),sc.pick⟩
end
noncomputable section
open WhirSharedPath (Instance initialState sourceWord)
open WhirBatchBridge (Data)
open WhirProofLoop (Proof)
open WhirProofRounds (attempt)
open WhirMultiProof (Cache extWord)
open WhirContinuation (Trace one two three endInput)
open WhirMerkleCache (cache)
open WhirSharedMachine (shared)
open WhirFoldTransfer (covered)

variable {S R : Type} {q g : ℕ} (pr : Digest) (sc : Schedule S R q g)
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
  Inputs pr 0 (first sc) sc.first u (initialState inst data beta eta) pre (sourceWord inst old eta)
    step start p.initial x (aux.second.src w1) ∧
  Inputs pr 1 (second sc) sc.second u (one aux inst data beta eta p x) x.reply.post w1
    step start p.second y (aux.third.src w2) ∧
  Inputs pr 2 (third sc) sc.third u (two aux inst data beta eta p x y) y.reply.post w2
    step start p.third z (aux.last.src w3) ∧
  Started pr sc.last u (three aux inst data beta eta p x y z) z.reply.post w3 ∧
  covered step start q sc.pick 34 (attempt u (endInput pr z tr.last)
    p.final ctx p.third.msg.nextRoot frozen (challenges tr.last)) u

theorem recover {tr : Trace}
    (ok : (OracleProgram.run (WhirContinuation.program (WhirFinalPath.Setup.build q (build pr sc))
      fuel inst data beta eta pre p tab) (shared u)).run.1 = some tr)
    (seen : Steps pr sc inst data beta eta pre p step start u old tr) :
    WhirAnswerMachine.Steps (build pr sc) inst data beta eta pre p step start u old tr := by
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
  obtain ⟨a,b,c,init,cover⟩ := seen
  exact ⟨wiring pr 0 (first sc) sc.first u _ _ _ step start _ _ _ hx a,
    wiring pr 1 (second sc) sc.second u _ _ _ step start _ _ _ hy b,
    wiring pr 2 (third sc) sc.third u _ _ _ step start _ _ _ hz c,
    seed pr 3 sc.last (WhirSchedule.last sc) u _ _ _ init,cover⟩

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
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) +
        WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
        (cost q gl b + cost q gr b) + WhirAnswerCache.cost q ∧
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
          Steps pr sc i d o.beta o.eta o.post p.proof machineStep prog w old tr) →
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
  obtain ⟨exc,sz,good⟩ := WhirAnswerMachine.machine pr fuel attempts mode stages ctx q
    left right link (build pr sc) hq
  refine ⟨exc,sz,?_⟩
  intro w out a p o pub continuation prog machineStep done old d i c aux P tracked
  apply good w out a p o done
  intro tr ok
  exact recover pr sc fuel i d o.beta o.eta o.post p.proof o.table machineStep prog w old
    ok (tracked tr ok)
end
end FormalProof4FHE.HasteBoots.WhirSchedule
