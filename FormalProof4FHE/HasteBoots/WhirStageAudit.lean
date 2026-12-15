module
public import FormalProof4FHE.HasteBoots.WhirStageReader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageAudit
open InputIndexedOracle NativeTranscript OracleProgram ObservationReplay
open NativeRootMessage (Digest)
open WhirStageReader (Spec Package Message pre stages)
open WhirSharedMachine (shared history)
open WhirForkExecution (Passed Check)
open WhirLookupRegistration (Setup Prelude rawBefore before Allowed monitored released)
open WhirPreludeCases (tape logs truthful)
open WhirAuxFork (Parent)
open WhirLocalMachine (enforce)
open WhirCausalVerifier (program)
open WhirForkVerifier (Wire Output)
open WhirRepresentative (step)
open scoped Classical
noncomputable section

variable {br ks : Setup} {pl pk rl rr n m k index : ℕ} {u : World} {log : List Observation}

theorem replay {A : Type} {p : Check A} {x : A} (h : Agrees (shared u) log) :
    Passed (tape log) log p x ↔ Passed u log p x := by
  constructor
  · intro ok
    have eq := (run_replay p).replay (shared (tape log)) (shared u)
      (fun o ho => h o (ok.2.subset ho))
    unfold Passed
    rw [eq]
    exact ok
  · intro ok
    have eq := (run_replay p).replay (shared u) (shared (tape log))
      (fun o ho => truthful h o (ok.2.subset ho))
    unfold Passed
    rw [eq]
    exact ok

variable (l : Spec pl rl) (z : Spec pk rr) (pr : Digest) (fuel attempts : ℕ)
    (mode : Prelude br ks index k) (packets : Parent → Package l z br ks n m k)

def Draws {p r : ℕ} (spec : Spec p r) (msg : Message spec) (w : World) (obs : List Observation) :=
  Passed w obs (WhirStageExecution.run pr fuel msg.head msg.values msg.cross
    msg.middle msg.suffix r) msg.out ∧
  spec.gamma (pre spec msg) = msg.out.gamma.2 ∧
  (spec.base (pre spec msg)).beta = msg.out.beta.2

def Pair (a : Parent) (w : World) (obs : List Observation) :=
  Draws pr fuel _ (packets a).left.payload w obs ∧
  Draws pr fuel _ (packets a).right.payload w obs

/-- This check consults the recorded responses only. A new query
absent from the prelude cannot be justified by the replay tape. -/
def test (obs : List Observation) :=
  ∀ a b, (run (rawBefore pr fuel attempts br ks mode) (shared (tape obs))).run.1 = some (a,b) →
    Pair l z pr fuel packets a (tape obs) obs

def audit : Prelude br ks index k :=
  { mode with gate := some fun obs =>
      (match mode.gate with | none => True | some f => f obs) ∧
        (test l z pr fuel attempts mode packets obs) }

theorem calls (w : World) :
    (run (before pr fuel attempts br ks (audit l z pr fuel attempts mode packets)) (shared w)).run.2 =
    (run (before pr fuel attempts br ks mode) (shared w)).run.2 := by
  simp only [before,audit,monitored]
  cases mode.gate <;> simp [monitored,rawBefore]

def Certificate :=
  ∀ obs ∈ logs (before pr fuel attempts br ks mode),
    test l z pr fuel attempts mode packets obs

theorem exactTest {a b} (ok : Passed u log (rawBefore pr fuel attempts br ks mode) (a,b))
    (check : test l z pr fuel attempts mode packets
      (run (rawBefore pr fuel attempts br ks mode) (shared u)).run.2) :
    Pair l z pr fuel packets a u log := by
  let p := rawBefore pr fuel attempts br ks mode
  let obs := (run p (shared u)).run.2
  have h : Agrees (shared u) obs := (run_replay p).truthful _
  have here : Passed u obs p (a,b) := ⟨ok.1,List.Sublist.refl _⟩
  obtain ⟨⟨xl,gl,bl⟩,⟨xr,gr,br'⟩⟩ := check a b ((replay h).mpr here).1
  have left := (replay h).mp xl
  have right := (replay h).mp xr
  exact ⟨⟨⟨left.1,left.2.trans ok.2⟩,gl,bl⟩,⟨right.1,right.2.trans ok.2⟩,gr,br'⟩

def Covers :=
  ∀ (w : World) (obs : List Observation) a b,
    Passed w obs (before pr fuel attempts br ks mode) (a,b) →
    Pair l z pr fuel packets a w obs

theorem observations (w : World) :
    (run (before pr fuel attempts br ks mode) (shared w)).run.2 =
      (run (rawBefore pr fuel attempts br ks mode) (shared w)).run.2 := by
  unfold before
  cases mode.gate <;> simp [monitored]

theorem certified (h : Certificate l z pr fuel attempts mode packets) :
    Covers l z pr fuel attempts mode packets := by
  intro w obs a b hit
  have raw := (released _ _ _ _ _ _ hit).2
  have m := WhirPreludeCases.success (p := before pr fuel attempts br ks mode) (w := w) hit.1
  rw [observations] at m
  exact exactTest l z pr fuel attempts mode packets raw (h _ m)

theorem complete (h : Covers l z pr fuel attempts mode packets) :
    Certificate l z pr fuel attempts mode packets := by
  intro obs mem a b eq
  obtain ⟨w,⟨x,y⟩,hw⟩ := (WhirPreludeCases.realized (p := before pr fuel attempts br ks mode)).mp mem
  have hit : Passed w obs (before pr fuel attempts br ks mode) (x,y) := by
    rw [Passed,hw]
    exact ⟨rfl,List.Sublist.refl _⟩
  have agree : Agrees (shared w) obs := by
    have good := (run_replay (before pr fuel attempts br ks mode)).truthful (shared w)
    rw [hw] at good
    exact good
  have localHit := (replay agree).mpr hit
  have same := (released _ _ _ _ _ _ localHit).2.1
  rw [eq] at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
  exact h _ _ _ _ localHit

theorem execution (w : World) :
    (run (before pr fuel attempts br ks (audit l z pr fuel attempts mode packets)) (shared w)).run =
      let raw := (run (before pr fuel attempts br ks mode) (shared w)).run
      (if test l z pr fuel attempts mode packets raw.2 then raw.1 else none,raw.2) := by
  apply Prod.ext
  · unfold before audit
    cases mode.gate <;> simp only [monitored,rawBefore,true_and]
    · rfl
    · split_ifs <;> first | rfl | tauto
  · exact calls l z pr fuel attempts mode packets w

theorem preserves (cert : Certificate l z pr fuel attempts mode packets) (w : World) :
    (run (before pr fuel attempts br ks (audit l z pr fuel attempts mode packets)) (shared w)).run =
      (run (before pr fuel attempts br ks mode) (shared w)).run := by
  rw [execution]
  refine Prod.ext ?_ rfl
  dsimp only
  cases h : (run (before pr fuel attempts br ks mode) (shared w)).run.1 with
  | none => simp
  | some x =>
    have pass := cert _ (WhirPreludeCases.success (p := before pr fuel attempts br ks mode) (w := w) h)
    rw [ite_eq_left pass]

theorem localCheck :
    Covers l z pr fuel attempts (audit l z pr fuel attempts mode packets) packets := by
  intro w obs a b hit
  obtain ⟨allow,raw⟩ := released _ _ _ _ _ _ hit
  exact exactTest l z pr fuel attempts mode packets raw allow.2

theorem guarded (job : Parent → WhirTerminalMachine.Job br ks n m k) :
    Covers l z pr fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts mode packets) job) packets := by
  intro w obs a b hit
  obtain ⟨allow,raw⟩ := released _ _ _ _ _ _ hit
  have h := ((WhirLocalMachine.condition _ _ _ _ _ _).mp allow).1
  exact exactTest l z pr fuel attempts mode packets raw h.2

variable (pow18 : Bool) [NeZero k] (q : ℕ) (ctx : Digest)

theorem accepted (h : Covers l z pr fuel attempts mode packets)
    (a : Parent) (p : Wire k) (o : Output k)
    (hit : (history (step k) q
      (program pow18 pr q fuel attempts mode (stages l z packets) ctx) u).1 =
      .inr (some (a,p,o))) :
    Pair l z pr fuel packets a u (history (step k) q
      (program pow18 pr q fuel attempts mode (stages l z packets) ctx) u).2 := by
  unfold program WhirMachineTransfer.original at hit
  have boot := (WhirForkVerifier.segment pr _ q _ fuel _ u a p o hit).1
  unfold WhirMultiplicity.prepare at boot
  obtain ⟨⟨x,b⟩,passed,ret⟩ := WhirForkExecution.split boot
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (WhirForkExecution.returned ret)
  exact h u _ _ b passed

open WhirLiftFreeze (Source)
open WhirJointBatch (main)
open WhirStageReader (planAt Report)
open MeasureTheory
variable {gl gr : ℕ} (left : Source br gl rl 18 228 19 1) (right : Source ks gr rr 18 228 19 1)

def Guarantee (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ w ∉ exc, ∀ a p (o : Output k),
      (history (step k) q prog w).1 = .inr (some (a,p,o)) →
      Report (index := index) l z pow18 pr q fuel attempts packets ctx left right prog w a p o ∧
      Pair l z pr fuel packets a w (history (step k) q prog w).2

theorem combine {bound : ENNReal} (covers : Covers l z pr fuel attempts mode packets)
    (guarantee : WhirStageReader.Guarantee l z pow18 pr q fuel attempts mode packets ctx
      left right bound) :
    Guarantee l z pr fuel attempts mode packets pow18 q ctx left right bound := by
  obtain ⟨e,sz,ok⟩ := guarantee
  exact ⟨e,sz,fun w ne a p o hit =>
    ⟨ok w ne a p o hit,accepted l z pr fuel attempts mode packets pow18 q ctx covers a p o hit⟩⟩

theorem localBound
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pr fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts mode packets)
        (WhirLiftTerminal.jobs (stages l z packets))) packets pow18 q ctx left right (1 / 2^81) :=
  combine l z pr fuel attempts _ packets pow18 q ctx left right
    (guarded l z pr fuel attempts mode packets _)
    (WhirStageReader.localBound l z pow18 pr q fuel attempts _ packets ctx left right
      dl dr hq hn hl hr fl fr)

theorem original
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (prior : WhirPreludeCases.Certificate pr fuel attempts mode (WhirLiftTerminal.jobs (stages l z packets)))
    (draws : Certificate l z pr fuel attempts mode packets) :
    Guarantee l z pr fuel attempts mode packets pow18 q ctx left right (1 / 2^81) :=
  combine l z pr fuel attempts mode packets pow18 q ctx left right
    (certified l z pr fuel attempts mode packets draws)
    (WhirStageReader.certified l z pow18 pr q fuel attempts mode packets ctx left right
      dl dr hq hn hl hr fl fr prior)

open WhirLiftTerminal (jobs)
open WhirCausalVerifier (tail)
open WhirMachineTransfer (loss)
open WhirMultiplicity (publicData)
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)

/-- Only accepting executions are charged for missing stage records. -/
def missed : Set World :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  {w | (∃ x, (history (step k) q prog w).1 = .inr (some x)) ∧
    ¬ test l z pr fuel attempts mode packets
      (run (rawBefore pr fuel attempts br ks mode) (shared w)).run.2}

theorem unchanged
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pr fuel attempts mode packets pow18 q ctx left right
      (1 / 2^81 +
        law (loss pr q fuel attempts mode (jobs (stages l z packets))
          (publicData ctx (registered (design (jobs (stages l z packets)))))
          (tail pow18 pr q fuel (stages l z packets) ctx)) +
        law (missed l z pr fuel attempts mode packets pow18 q ctx)) := by
  obtain ⟨exc,sz,ok⟩ := WhirStageReader.unchanged l z pow18 pr q fuel attempts mode packets ctx
    left right dl dr hq hn hl hr fl fr
  refine ⟨exc ∪ missed l z pr fuel attempts mode packets pow18 q ctx,
    (measure_union_le _ _).trans (add_le_add sz le_rfl),?_⟩
  intro w out a p o hit
  refine ⟨ok w (fun h => out (.inl h)) a p o hit,?_⟩
  have pass : test l z pr fuel attempts mode packets
      (run (rawBefore pr fuel attempts br ks mode) (shared w)).run.2 :=
    by_contra fun fail => out (.inr ⟨⟨_,hit⟩,fail⟩)
  unfold program WhirMachineTransfer.original at hit
  have boot := (WhirForkVerifier.segment pr _ q _ fuel _ w a p o hit).1
  unfold WhirMultiplicity.prepare at boot
  obtain ⟨⟨x,b⟩,passed,ret⟩ := WhirForkExecution.split boot
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (WhirForkExecution.returned ret)
  exact exactTest l z pr fuel attempts mode packets (released _ _ _ _ _ _ passed).2 pass

end
noncomputable section
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirStageWire (place publicLayout rowFrame masked unmasked)
open WhirSharedMachine (history)
open WhirGkrBooks (Located schema)
open WhirLiftFreeze (Source)
open WhirLookupRegistration (Setup)
open WhirJointBatch (Measured main)
open WhirJointWeights (compress)
open WhirAgreement (mix)
open WhirLiftBatch (unblind)
open WhirLiftCache (words)
open WhirMerkleCache (cache)
open WhirDeltaParent (child)
open WhirOtp (Memory)
open WhirCacheAgreement (Commitments)
open WhirLiftPhysical (tables)
open WhirJointSource (physical)
open WhirGkrTree (Identity)

open WhirStageReader (lift read Branch Recovered pre)
open WhirStageAcceptance (Pads)
variable {s : Setup} {n m g r q index : ℕ}
    {S R : Type} {step : S → OracleMachine.Command S R} {start : S}
    {pr : Digest} {u : World} {comm : Commitments}
    {c : WhirGkrLayout.Chain s n m} {data : WhirGkrTerminal.Data s}
    {cfg : Spec data.shape.extra r} {b : Branch c data cfg}
    {src : Source s g r 18 228 19 1} {a aux : Memory} {fuel : ℕ}

theorem recover
    (draws : Draws pr fuel cfg b.payload u (history step q start u).2)
    (h : Recovered b src pr step start q index u comm a aux) :
  let msg := b.payload
  let pre := pre cfg msg
  let d := read cfg pr pre
  let pos := place (cfg.book.parts cfg.j) b.reg msg.values
  ∃ par first final, Located pr step start q index u comm c par first final ∧
    (src.desc par = schema data → src.layout par = publicLayout (cfg.book.parts cfg.j) b.reg →
    (child pr par u).input <+: msg.head ++ rowFrame cfg.shape msg.values →
    Pads d a → d.word = words (src.groups par) 19 1 (cache step start q u) →
    WhirLiftBatch.inner 18 228 main.cert.A main.xs (compress d.pkt.weights d.beta) d.alpha
      (unblind (d.init + mix (masked d) msg.out.fold.xs) msg.rhs) msg.out.first.2 msg.out.second.2 →
    ∃ vals tails, Measured 18 (compress d.pkt.weights d.beta) d.alpha (unmasked d) vals tails ∧
      Identity c data (tables c data (lift b) (physical c data (lift b) pos vals)) a aux) := by
  obtain ⟨par,fst,last,loc,ok⟩ := h
  exact ⟨par,fst,last,loc,fun desc layout pref =>
    ok desc layout pref ⟨fuel,draws.1⟩ draws.2.1 draws.2.2⟩

end
end FormalProof4FHE.HasteBoots.WhirStageAudit
