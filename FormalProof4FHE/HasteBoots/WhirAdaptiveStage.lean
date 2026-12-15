module
public import FormalProof4FHE.HasteBoots.WhirStageReader
public import FormalProof4FHE.HasteBoots.WhirAdaptiveJoint

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAdaptiveStage
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirStageWire
open WhirStageLedger (InLedger discharged)
open WhirStageExecution (Trace receipts)
open WhirForkExecution (Passed)
open WhirSharedMachine (history)
open WhirGkrBooks (Located schema)
open WhirLiftFreeze (Source Result)
open WhirLiftTerminal (Stage fill)
open WhirLookupRegistration (Setup)
open WhirJointBatch (Measured main)
open WhirJointWeights (compress)
open WhirAgreement (mix)
open WhirLiftBatch (unblind)
open WhirLiftCache (words)
open WhirMerkleCache (cache)
open WhirDeltaParent (child)
open WhirOtp (Memory wire)
open WhirCausalStages (Plan)
open WhirCacheAgreement (Commitments All)
open WhirLiftPhysical (tables)
open WhirJointSource (physical)
open WhirGkrTree (Identity)
noncomputable section

open WhirStageAllocation (Allocated Mask mask matching)
open WhirStageAcceptance (Pads Closes asPlan)
open WhirRowReplay (stride)
open WhirLiftPhysical (tag)
open WhirStageTrial (betaTag)

open scoped Classical
open WhirStageReader (Spec Branch read pre lift check Sampled parsed lengthAt)
open WhirAdaptiveMemory (Available)
open WhirStageTrial (Safe)
open WhirDeltaParent (Parent)
open WhirLiftCache (Groups)

variable {s br ks : Setup} {n m k g r t p size : ℕ}
    {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) (pr ctx : Digest) (index : ℕ) (cfg : WhirOodBinding.Config 15 2 13 106 size)
    (L : ℕ) (reader : Input → Batch r t)

def actual (a : Memory) (x : Input) := { reader x with mem := a }

def select (u : World) (a : Memory) (x : Input) :=
  if Available step start q pr ctx index cfg u x a then actual reader a x else reader x

/-- Lift a fixed reader's stage guarantee to the extracted memory, uniformly
over all eligible prefixes and all extractions in the realized world. -/
theorem upgrade (spec : Spec p r) (groups : Parent → Groups g r) :
    ∃ exc : Set World, law exc ≤ WhirAdaptiveJoint.budget q 20 ∧
      ∀ u ∉ exc, Safe groups step start q pr ctx index cfg (plan L reader)
        (parser spec.book spec.j) (back spec.shape pr) (builder pr spec.book) u →
      ∀ a, Safe groups step start q pr ctx index cfg
        (plan L (select step start q pr ctx index cfg reader u a))
        (parser spec.book spec.j) (back spec.shape pr) (builder pr spec.book) u := by
  obtain ⟨exc,sz,ok⟩ := WhirAdaptiveJoint.main_sound step start pr L q ctx index cfg r
    (plan L reader).w (plan L reader).alpha
    (fun x a => (plan L (actual reader a)).init x)
    (fun x i a => (plan L (actual reader a)).rows x i)
  refine ⟨exc,sz,?_⟩
  intro u out safe a
  refine ⟨safe.1,safe.2.1,?_⟩
  intro x last suffix post final t g h len runs d1 d2
  by_cases av : Available step start q pr ctx index cfg u x a
  · simpa only [plan,select,ite_eq_left av,actual] using
      ok u out x last suffix post final t g h len runs d1 d2 a av
  · simpa only [plan,select,ite_eq_right av] using
      safe.2.2 x last suffix post final t g h len runs d1 d2

variable {c : WhirGkrLayout.Chain s n m} {data : WhirGkrTerminal.Data s}
    {spec : Spec data.shape.extra r} (b : Branch c data spec)
    (src : Source s g r 18 228 19 1)

def Recovered (pr : Digest) (step : S → OracleMachine.Command S R) (start : S) (q index : ℕ)
    (u : World) (comm : Commitments) (a aux : Memory) :=
  let msg := b.payload
  let pre := pre spec msg
  let d := read spec pr pre
  let pos := place (spec.book.parts spec.j) b.reg msg.values
  ∃ par first final, Located pr step start q index u comm c par first final ∧
    (src.desc par = schema data → src.layout par = publicLayout (spec.book.parts spec.j) b.reg →
    (child pr par u).input <+: msg.head ++ rowFrame spec.shape msg.values →
    Sampled spec msg pr u (history step q start u).2 →
    spec.gamma pre = msg.out.gamma.2 → (spec.base pre).beta = msg.out.beta.2 →
    d.word = words (src.groups par) 19 1 (cache step start q u) →
    WhirLiftBatch.inner 18 228 main.cert.A main.xs (compress d.pkt.weights d.beta) d.alpha
      (unblind (d.init + mix (masked d) msg.out.fold.xs) msg.rhs) msg.out.first.2 msg.out.second.2 →
    ∃ vals tails, Measured 18 (compress d.pkt.weights d.beta) d.alpha (unmasked { d with mem := a }) vals tails ∧
      Identity c data (tables c data (lift b) (physical c data (lift b) pos vals)) a aux)


variable {step start q pr ctx index cfg} {u : World} {comm : Commitments}
    {late : WhirMultiProof.Cache} {packData : WhirBatchBridge.Data}
    {beta : K} {mask : WhirBatchBridge.Mask}

theorem recover {stage : Stage br ks n m k} {aux : Memory}
    (e : WhirEtaBase.Extraction ((WhirBatchBridge.packet comm late packData beta mask).frame cfg))
    (zero : ∀ j, ((WhirMultiplicity.circuit (WhirGkrCircuit.spec
      (WhirTerminalCircuit.built (fill stage).layout))).equations j).value (e.base 0) (e.base 3) = 0)
    (safe : Safe src.groups step start q pr ctx index cfg
      (plan (lengthAt spec pr) (select step start q pr ctx index cfg (read spec pr) u (e.base 0)))
      (parser spec.book spec.j) (back spec.shape pr) (builder pr spec.book) u)
    (domain : comm.ctx = ctx) (held : All comm late (cache step start q u))
    (result : Result src pr step start q index u comm c data (lift b) (e.base 0) aux)
    (code : src.code = main) (entry : InLedger stage (check spec b.payload).ts b.payload.rhs) :
    Recovered b src pr step start q index u comm (e.base 0) aux := by
  let rd := select step start q pr ctx index cfg (read spec pr) u (e.base 0)
  obtain ⟨par,fst,last,loc,ok⟩ := WhirStageAcceptance.close stage src
    (asPlan spec.book spec.j (lengthAt spec pr) rd) c data (lift b) e aux zero safe domain held result
    spec.book spec.j (lengthAt spec pr) rd
    b.reg b.payload.values rfl code rfl spec.plain
  refine ⟨par,fst,last,loc,?_⟩
  intro desc layout pref run ga be word inner
  obtain ⟨len,pkt⟩ := parsed spec b.payload run ga
  obtain ⟨fuel,h⟩ := run
  obtain ⟨drawG,drawB,_⟩ := receipts pr fuel b.payload.head b.payload.values b.payload.cross
    b.payload.middle b.payload.suffix h
  obtain ⟨_,_,dg,_⟩ := drawG
  obtain ⟨_,_,db,_⟩ := drawB
  have gp := (WhirRowReplay.extension pr tag dg).2
  have bp := (WhirRowReplay.extension pr betaTag db).2
  have av : Available step start q pr ctx index cfg u (pre spec b.payload) (e.base 0) := by
    refine ⟨par,comm,late,packData,beta,mask,e,loc.1,loc.2.2.1,pref.trans ?_,domain,loc.2.1,held,rfl⟩
    have gsub : b.payload.head ++ rowFrame spec.shape b.payload.values <+: b.payload.out.gamma.1 :=
      gp ▸ List.take_prefix _ _
    have bsub : b.payload.out.gamma.1 ++ crossFrame spec.shape b.payload.cross <+: b.payload.out.beta.1 :=
      bp ▸ List.take_prefix _ _
    exact gsub.trans ((List.prefix_append _ _).trans (bsub.trans (List.prefix_append _ _)))
  have eq := matching spec.book spec.alloc spec.off spec.cap b.payload.values b.payload.cross
    b.payload.out.gamma.2 b.payload.out.beta.2 b.payload.out.fold.xs b.payload.rhs
    (read spec pr (pre spec b.payload)) rfl pkt be
  unfold check at entry
  rw [eq] at entry
  have pass := ok desc layout b.payload.head b.payload.cross b.payload.middle b.payload.suffix fuel
    b.payload.out b.payload.rhs pref h len
  have same : rd (pre spec b.payload) = actual (read spec pr) (e.base 0) (pre spec b.payload) :=
    ite_eq_left av
  unfold pre at same
  rw [same] at pass
  exact pass pkt be ⟨rfl,fun _ => rfl⟩ word entry inner

open WhirStageReader (planAt resize)
open WhirParameters (goldExt4Size)
variable (step start q pr ctx index cfg)

def Ready (spec : Spec p r) (groups : Parent → Groups g r) (w : World) :=
  ∀ a, Safe groups step start q pr ctx index cfg
    (plan (lengthAt spec pr) (select step start q pr ctx index cfg (read spec pr) w a))
    (parser spec.book spec.j) (back spec.shape pr) (builder pr spec.book) w

theorem resized (spec : Spec p r) (groups : Parent → Groups g r) {p' : ℕ}
    (h : p = p') (w : World) :
    Ready step start q pr ctx index cfg (resize spec h) groups w =
      Ready step start q pr ctx index cfg spec groups w := by
  subst p'
  rfl

theorem numeric (hq : q ≤ 2^128) :
    (q : ENNReal) * (1 / 2^135) + WhirAdaptiveJoint.budget q 20 ≤ q * (1 / 2^135 + 1 / 2^140) := by
  have h := WhirForkCache.numeric q hq
  unfold WhirAdaptiveJoint.budget WhirAdaptiveMemory.cost WhirPriorScalars.rate
  refine (add_le_add le_rfl (add_le_add (add_le_add h le_rfl)
    (add_le_add (add_le_add h le_rfl) (add_le_add h le_rfl)))).trans ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have nz : (goldExt4Size : ENNReal) ≠ 0 := by exact_mod_cast (by decide +kernel : goldExt4Size ≠ 0)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast]
  norm_num [goldExt4Size,WhirParameters.goldilocksPrime]

theorem protect (spec : Spec p r) (groups : Parent → Groups g r)
    (hq : q ≤ 2^128) (hg : g ≤ 2^64) (fits : (planAt spec pr).DegreeBound) :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^135 + 1 / 2^140) ∧
      ∀ w ∉ exc, Ready step start q pr ctx index cfg spec groups w := by
  obtain ⟨e,se,he⟩ := WhirStageTrial.safe groups step start q pr ctx index cfg
    (plan (lengthAt spec pr) (read spec pr)) (parser spec.book spec.j)
    (back spec.shape pr) (builder pr spec.book)
  obtain ⟨f,sf,hf⟩ := upgrade step start q pr ctx index cfg (lengthAt spec pr) (read spec pr) spec groups
  exact ⟨e ∪ f,(MeasureTheory.measure_union_le _ _).trans
    ((add_le_add (se.trans (WhirStageTrial.numeric q g r _ _ hq hg fits)) sf).trans (numeric q hq)),
    fun w out => hf w (fun h => out (.inr h)) (he w (fun h => out (.inl h)))⟩

end
end FormalProof4FHE.HasteBoots.WhirAdaptiveStage
