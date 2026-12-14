module
import all Init.Data.String.Defs
public import FormalProof4FHE.HasteBoots.WhirSeedPrefix
public import FormalProof4FHE.HasteBoots.WhirPrefixRisk

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirSeedTiming
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirSharedMachine (history seen shared exposed)
open WhirSeedPrefix (key bad available)
open WhirJointQueries (Seed Nonce seedPhase powInput)
open WhirProofRounds (draw Queries commit)
open WhirProofLoop (Stage Output after roundProgram)
open WhirForkExecution (Passed Check split returned)
open WhirAttemptReceipt (Available)
open WhirRepresentative (Geometry empty program final Reached step first second third Timing)
open WhirContinuation (Trace endInput)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open NativeRootMessage (Digest)
noncomputable section

variable {S R : Type} (stepFn : S → OracleMachine.Command S R) (start : S) (q l : ℕ)
    {u : World} {t g b d j fuel round : ℕ}

def Issued (s : Seed) (w : World) :=
  ∃ tr, 11 ≤ tr.input.length ∧ (seedPhase tr w).run.1 = s ∧ seen stepFn (key tr) q start w = true

theorem drawn {tr : Transcript} {n : Nonce} {a : Queries}
    (long : 11 ≤ tr.input.length)
    (ok : Passed u (history stepFn q start u).2 (draw tr n g b t) a) :
    Issued stepFn start q a.seed u := by
  refine ⟨tr,long,(WhirProofRounds.drawn ok).1.symm,?_⟩
  have sub := (WhirSeedCut.drawPrefix tr u n g b t).subset
  let y := bytes u (key tr) 0 32
  have mem : Observation.output (key tr) 0 y ∈ (seedPhase tr u).run.2 := by
    rw [seedPhase,challenge_observations]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  exact List.any_eq_true.mpr ⟨_,ok.2.subset (sub (List.mem_append_left _ mem)),
    by simp [exposed,y,bytes]⟩

theorem issued {e : WhirOodBinding.Edge S R q b j d t g} {state : WhirSharedSumcheck.State WhirGoldFour.K}
    {xs : Input} {stage : Stage j} {out : Output j} {opening : List ℕ → Check Unit}
    (h : Passed u (history stepFn q start u).2
      (roundProgram round fuel q e state xs stage opening) out) :
    Issued stepFn start q out.reply.queries.seed u := by
  obtain ⟨_,_,rest⟩ := split h
  obtain ⟨_,he,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨_,_,rest⟩ := split he
  obtain ⟨_,ha,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  refine drawn stepFn start q ?_ ha
  simp only [WhirProofRounds.afterPoint,appendBytes,absorb,List.length_append,
    TranscriptFrame.encode_length]
  omega

def counts (t : ℕ) := t = 106 ∨ t = 78 ∨ t = 47 ∨ t = 34

theorem domain {tr : Transcript} (long : 11 ≤ tr.input.length) (valid : counts t) :
    WhirCompletion.eligible t (key tr) := by
  constructor
  · have len : (utf8 "WHIR PoW seed v1").length = 16 := by decide +kernel
    simp only [key,requestInput,absorb,List.length_append,TranscriptFrame.encode_length,
      TranscriptFrame.littleEndian_length,len]
    omega
  intro s n eq
  have suffix := congrArg WhirScalarPool.suffix eq
  rw [key,WhirJointQueries.queryInput,WhirScalarPool.request,WhirScalarPool.request] at suffix
  rcases valid with rfl|rfl|rfl|rfl <;> revert suffix <;> decide +kernel

theorem found {s : Seed} {n : Nonce} (hl : l ≤ 32) (safe : u ∉ bad stepFn start q l)
    (origin : Issued stepFn start q s u) (valid : counts t) :
    Available stepFn start q t s n u := by
  obtain ⟨tr,long,rfl,hit⟩ := origin
  exact available stepFn start q l hl safe hit (domain long valid)

variable {n m k : ℕ} (z : Geometry g) (pr : Digest) [NeZero k] (pub : Public n m k)
    (init : Check (Parent × WhirForkVerifier.Wire k)) (fuel : ℕ)

/-- No schedule hypothesis is needed, including for reads at nonzero
offsets and scalar samples still unknown at the first trial probe. -/
theorem timing {w : World} {a : Parent} {p : WhirForkVerifier.Wire k}
    {o : WhirForkVerifier.Output k} {tr : Trace}
    (hl : l ≤ 32) (safe : w ∉ bad (step k) (program pr pub q fuel init (empty z)) q l)
    (ok : Reached z pr pub q fuel init w a p o tr) :
    Timing z pr pub q fuel init w p o tr := by
  let prog := program pr pub q fuel init (empty z)
  obtain ⟨pre,seg,_⟩ := WhirOrderedSchedule.tail pr pub (init := init)
    (after := fun a p o => WhirForkExecution.next (WhirRepresentative.run pr pub q fuel (empty z) a p o)
      fun _ => .pure (some ())) (q := q) (fuel := fuel) (u := w) (a := a) (p := p) (o := o) ok.1
  obtain ⟨actual,inside,_⟩ := WhirOrderedSchedule.split seg
  have eq := Option.some.inj (inside.1.symm.trans ok.2)
  subst actual
  have pass := WhirOrderedSchedule.passed inside inside.2
  obtain ⟨x,hx,rest⟩ := split pass
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨v,hv,rest⟩ := split rest
  obtain ⟨r,_,rest⟩ := split rest
  obtain ⟨_,finish,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨ans,ha,_⟩ := split finish
  have last := drawn (step k) prog q (by
    simp only [commit,appendBytes,absorb,List.length_append,TranscriptFrame.encode_length]
    omega) ha
  rw [(WhirProofRounds.drawn ha).1] at last
  exact ⟨Or.inr (found (step k) prog q l hl safe (issued (step k) prog q hx) (.inl rfl)),
    Or.inr (found (step k) prog q l hl safe (issued (step k) prog q hy) (.inr (.inl rfl))),
    Or.inr (found (step k) prog q l hl safe (issued (step k) prog q hv) (.inr (.inr (.inl rfl)))),
    Or.inr (found (step k) prog q l hl safe last (.inr (.inr (.inr rfl))))⟩

theorem late_bound (hl : l ≤ 32) :
    law (WhirReaderRisk.late z pr pub q fuel init) ≤
      WhirSeedPrefix.risk q 32 + WhirSeedPrefix.risk q l := by
  let prog := program pr pub q fuel init (empty z)
  refine (measure_mono ?_).trans (WhirSeedPrefix.bound (step k) prog q l hl)
  rintro w ⟨a,p,o,tr,ok,no⟩
  exact Classical.byContradiction fun safe => no (timing q l z pr pub init fuel hl safe ok)

theorem full32 (hq : q ≤ 2^46) :
    law (WhirReaderRisk.late z pr pub q fuel init) ≤ 1 / 2^163 :=
  (late_bound q 32 z pr pub init fuel le_rfl).trans (WhirSeedPrefix.full32 q hq)

/-- The only remaining reader loss is cross-world cache disagreement. -/
theorem sum_bound (hq : q ≤ 2^46) :
    WhirReaderRisk.risk z pr pub q fuel init ≤ 1 / 2^163 +
      ∑' x, WhirPrefixRisk.pair z pr pub q fuel init x :=
  (WhirPrefixRisk.bound z pr pub q fuel init).trans
    (add_le_add (full32 q z pr pub init fuel hq) le_rfl)

theorem rate (hq : q ≤ 2^46) (e : ENNReal)
    (small : ∀ x, WhirPrefixRisk.pair z pr pub q fuel init x ≤
      law (WhirPrefixRisk.reaches z pr pub q fuel init x) * e) :
    WhirReaderRisk.risk z pr pub q fuel init ≤ 1 / 2^163 + 4 * e :=
  (WhirPrefixRisk.rate z pr pub q fuel init e small).trans
    (add_le_add (full32 q z pr pub init fuel hq) le_rfl)

end
end FormalProof4FHE.HasteBoots.WhirSeedTiming
