module
public import FormalProof4FHE.HasteBoots.WhirCausalStages
public import FormalProof4FHE.HasteBoots.WhirStageLedger
public import FormalProof4FHE.HasteBoots.WhirStageExecution

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageAcceptance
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

variable {s br ks : Setup} {n m k g r t q index aSize : ℕ} {sh : Shape}
    {S R : Type} {step : S → OracleMachine.Command S R} {start : S}
    {pr ctx : Digest} {u : World} {comm : Commitments} {late : WhirMultiProof.Cache}
    {cfg : WhirOodBinding.Config 15 2 13 106 aSize}
    {packData : WhirBatchBridge.Data} {b : K} {mask : WhirBatchBridge.Mask}

open WhirOtp (pad rowPad residual recorded check_iff)
open WhirStageRows (aggregate)

/-- Only the initial pad and the combined pad of each physical row are observed. -/
def Pads (d : Batch r t) (a : Memory) :=
  pad d.mem d.offset = pad a d.offset ∧
  ∀ i : Fin r, rowPad d.mem d.beta (terms d) i.val = rowPad a d.beta (terms d) i.val

theorem support {d : Batch r t} {a : Memory}
    (same : ∀ off, ((∃ j : Fin 4, off = d.offset + j.val) ∨
      ∃ (i : Fin r) (j : Fin (t+1)) (v : K), (off,v) ∈ terms d i.val j ∧ v ≠ 0) →
      d.mem off = a off) : Pads d a := by
  constructor
  · unfold pad
    exact congrArg _ (funext fun i => same _ (.inl ⟨i,rfl⟩))
  intro i
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (d.beta ^ j.val * ·)
  unfold WhirOtp.eval
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨off,v⟩ hv
  by_cases h : v = 0
  · simp [h]
  · exact congrArg (· • v) (same off (.inr ⟨i,j,v,hv,h⟩))

theorem row (d : Batch r t) (a : Memory) (i : Fin r) :
    (aggregate (d.pkt.claims i) d.beta).read a =
      (masked d i).2.1 - rowPad a d.beta (terms d) i.val := by
  simp only [aggregate,WhirStageRows.Claim.read,WhirStageWeights.packed_eval,masked,
    rowPad,terms,i.isLt,↓reduceDIte,WhirAuxLinear.combine]

theorem transfer {d : Batch r t} {a : Memory} {coeff : Fin r → K} {y : K}
    (agree : Pads d a) (h : residual a (wire d.offset d.beta (terms d) coeff) y = 0) :
    residual d.mem (wire d.offset d.beta (terms d) coeff) y = 0 := by
  rw [recorded,check_iff] at h ⊢
  rw [agree.1]
  exact h.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    congrArg (coeff i * ·) (agree.2 i).symm))

def asPlan {p : ℕ} (bk : Book sh p r t) (j : Fin (t+1)) (L : ℕ) (read : Input → Batch r t) :
    Plan r := ⟨sh,p,t,bk,j,L,read⟩

variable (stage : Stage br ks n m k) (src : Source s g r 18 228 19 1)
    (p : Plan r) (c : WhirGkrLayout.Chain s n m) (data : WhirGkrTerminal.Data s)
    (z : WhirLiftSource.Lift c data)

def Closes (pr : Digest) (step : S → OracleMachine.Command S R) (start : S) (q index : ℕ)
    (u : World) (comm : Commitments) (a aux : Memory) :=
  ∀ {sh : Shape} {t : ℕ} (bk : Book sh data.shape.extra r t) (j : Fin (t+1))
    (L : ℕ) (read : Input → Batch r t) (reg : Registration c data (bk.parts j))
    (values : (rows sh).Val),
    p = asPlan bk j L read →
    src.code = main →
    z = construct (bk.parts j) reg values →
    (bk.parts j).transpose = id →
    ∃ par first final, Located pr step start q index u comm c par first final ∧
      ∀ (_ : src.desc par = schema data) (_ : src.layout par = publicLayout (bk.parts j) reg),
      ∀ (head : Input) (cross : (crosses sh).Val) (middle suffix : Input)
        (fuel : ℕ) (out : Trace r) (maskValue : K),
      let pre := out.beta.1 ++ middle
      let d := read pre
      (child pr par u).input <+: head ++ rowFrame sh values →
      Passed u (history step q start u).2
        (WhirStageExecution.run pr fuel head values cross middle suffix r) out →
      pre.length = L → d.pkt = assemble bk values cross out.gamma.2 → d.beta = out.beta.2 →
      Pads d a → d.word = words (src.groups par) 19 1 (cache step start q u) →
      InLedger stage (wire d.offset d.beta (terms d) out.fold.xs) maskValue →
      WhirLiftBatch.inner 18 228 main.cert.A main.xs (compress d.pkt.weights d.beta) d.alpha
        (unblind (d.init + mix (masked d) out.fold.xs) maskValue) out.first.2 out.second.2 →
      let lift := construct (bk.parts j) reg values
      let pos := place (bk.parts j) reg values
      ∃ vals tails, Measured 18 (compress d.pkt.weights d.beta) d.alpha (unmasked d) vals tails ∧
        Identity c data (tables c data lift (physical c data lift pos vals)) a aux

theorem close (e : WhirEtaBase.Extraction
      ((WhirBatchBridge.packet comm late packData b mask).frame cfg)) (aux : Memory)
    (zero : ∀ j, ((WhirMultiplicity.circuit (WhirGkrCircuit.spec
      (WhirTerminalCircuit.built (fill stage).layout))).equations j).value (e.base 0) (e.base 3) = 0)
    (safe : WhirStageTrial.Safe src.groups step start q pr ctx index cfg
      (plan p.len p.read) (parser p.book p.j) (back p.sh pr) (builder pr p.book) u)
    (domain : comm.ctx = ctx) (held : All comm late (cache step start q u))
    (result : Result src pr step start q index u comm c data z (e.base 0) aux) :
    Closes stage src p c data z pr step start q index u comm (e.base 0) aux := by
  intro sh t bk j L read reg values planEq srcEq liftEq plain
  rw [planEq] at safe
  have hsrc : src = WhirJointBatch.source src.desc src.layout src.groups := by
    change src = ⟨main,src.desc,src.layout,src.groups⟩
    rw [← srcEq]
  rw [hsrc,liftEq] at result
  obtain ⟨par,fst,final,loc,good⟩ := WhirStageWire.verify bk j plain safe domain held e _ _ aux result
  refine ⟨par,fst,final,loc,?_⟩
  intro desc layout head cross middle suffix fuel out maskValue pre d pref run len pkt beta mem word entry inner
  obtain ⟨ga,be,fold,x,y⟩ := receipts pr fuel head values cross middle suffix run
  have alignedLayout := fits _ reg values
  rw [← layout] at alignedLayout
  have pass := good (place _ reg values) desc alignedLayout
    head out.gamma.1 out.beta.1 values cross out.gamma.2 out.beta.2 pref ga be (aligned _ reg values)
  have weights : (plan L read).w pre =
      compress (assemble bk values cross out.gamma.2).weights out.beta.2 := by
    change compress d.pkt.weights d.beta = _
    rw [pkt,beta]
  apply pass pre out.fold.post suffix out.first.1 out.second.1 out.fold.xs out.first.2
    out.second.2 len weights fold x y _ (unmasked d)
  · intro i
    exact .inr ⟨i,(plan_row L read pre i).symm⟩
  · exact fun i => congrFun word i
  · intro i
    rw [← pkt,← beta,unmasked_eq,row,row,mem.2 i]
  · have v : (fun i : Fin r => (plan L read).rows pre i.val) = unmasked d :=
      funext (plan_row L read pre)
    dsimp only [asPlan]
    rw [v]
    rw [← otp d out.fold.xs maskValue (transfer mem (discharged stage zero entry))] at inner
    exact inner

end
noncomputable section
open WhirAuxFork (Parent)
open scoped Classical
open MeasureTheory
open WhirLiftFreeze (Source Result)
open WhirLookupRegistration (Setup)
variable {br ks : Setup} {n m k gl gr rl rr : ℕ}
open WhirLiftTerminal (Stage jobs Sound)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (design Seen)
open WhirGkrLink (Checked)
open WhirGkrCircuit (registered Verified)
open WhirGkrTerminal (Valid)
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirMultiplicity (publicData circuit)
open WhirForkVerifier (Wire Output stage inst)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirDeltaGroups (Separated)

open WhirCausalVerifier (setup program)
open WhirCausalStages (Both)
open WhirRepresentative (step)
open WhirLocalMachine (enforce)
variable {index : ℕ}
    (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel attempts : ℕ)
    (mode : Prelude br ks index k) (stages : Parent → Stage br ks n m k) (ctx : Digest)
    (left : Source br gl rl 18 228 19 1) (right : Source ks gr rr 18 228 19 1)

variable (l : Plan rl) (r : Plan rr)

/-- The same extraction witnesses all circuit checks and both stage implications. -/
def Joint (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (w : World)
    (a : Parent) (p : Wire k) (o : Output k) :=
  let machineStep := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))
  let pub := publicData ctx (registered (design (jobs stages)))
  let cfg := setup pow18 pr q stages ctx
  let old := oldAt machineStep prog q pr etaTag o.preEta w
  let d := stage pub a p o.batch o.lin o.fold
  let i := inst pub a p d o.beta
  let c := circuit (registered (design (jobs stages)) a)
  let aux := WhirFinalPath.Setup.build q cfg
  let P := pack i old d o.beta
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
      (stages a).right (e.base 0) (e.base 2) ∧
    Closes (stages a) left l _ _ (stages a).left pr machineStep prog q index w
      i.commitments (e.base 0) (e.base 1) ∧
    Closes (stages a) right r _ _ (stages a).right pr machineStep prog q index w
      i.commitments (e.base 0) (e.base 2)

def Bound (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode stages ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ u ∉ exc, ∀ a p (o : Output k),
      (history (step k) q prog u).1 = .inr (some (a,p,o)) →
      Joint (index := index) pow18 pr q fuel attempts stages ctx left right l r prog u a p o

theorem combine {bound : ENNReal}
    (h : Both pow18 pr q fuel attempts mode stages ctx left right l r bound) :
    Bound pow18 pr q fuel attempts mode stages ctx left right l r bound := by
  obtain ⟨exc,sz,good⟩ := h
  refine ⟨exc,sz,?_⟩
  intro u ne a p o hit
  obtain ⟨report,held,sl,sr⟩ := good u ne a p o hit
  obtain ⟨seen,cl,cr,metadata,e,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR⟩ := report
  refine ⟨seen,cl,cr,metadata,e,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,?_,?_⟩
  · exact close (stages a) left l _ _ (stages a).left e _ zero sl rfl held resL
  · exact close (stages a) right r _ _ (stages a).right e _ zero sr rfl held resR

theorem localBound
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : l.DegreeBound) (fr : r.DegreeBound) :
    Bound pow18 pr q fuel attempts (enforce pr fuel attempts mode (jobs stages))
        stages ctx left right l r (1 / 2^81) :=
  combine pow18 pr q fuel attempts _ stages ctx left right l r
    (WhirCausalStages.localBound pow18 pr q fuel attempts mode stages ctx left right l r
      hq hn hl hr fl fr)

theorem certified
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : l.DegreeBound) (fr : r.DegreeBound)
    (cert : WhirPreludeCases.Certificate pr fuel attempts mode (jobs stages)) :
    Bound pow18 pr q fuel attempts mode stages ctx left right l r (1 / 2^81) :=
  combine pow18 pr q fuel attempts _ stages ctx left right l r
    (WhirCausalStages.certified pow18 pr q fuel attempts mode stages ctx left right l r
      hq hn hl hr fl fr cert)

open WhirMachineTransfer (loss passes original)
open WhirCausalVerifier (tail)
open WhirPrefixCongruence (done logs frozen cache_same)
open OracleProgram (run)
open WhirSharedMachine (shared)

/-- The unmodified pipeline only incurs extra loss on accepted runs
where the local prelude check fails. -/
theorem unchanged
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : l.DegreeBound) (fr : r.DegreeBound) :
    Bound pow18 pr q fuel attempts mode stages ctx left right l r
      (1 / 2^81 +
        law (loss pr q fuel attempts mode (jobs stages)
          (publicData ctx (registered (design (jobs stages)))) (tail pow18 pr q fuel stages ctx))) := by
  obtain ⟨e,sz,good⟩ := localBound pow18 pr q fuel attempts mode stages ctx left right l r hq hn hl hr fl fr
  let pub := publicData ctx (registered (design (jobs stages)))
  let after := tail pow18 pr q fuel stages ctx
  let bad := loss pr q fuel attempts mode (jobs stages) pub after
  let prog := program pow18 pr q fuel attempts mode stages ctx
  refine ⟨e ∪ bad,(measure_union_le _ _).trans (add_le_add sz le_rfl),?_⟩
  intro w outside a p o completed
  have ok : passes pr fuel attempts mode (jobs stages) w :=
    by_contra fun fail => outside (.inr ⟨⟨_,completed⟩,fail⟩)
  let checked := original pr fuel attempts (enforce pr fuel attempts mode (jobs stages))
    (jobs stages) pub after
  have eq : (run checked (shared w)).run = (run prog (shared w)).run :=
    WhirMachineTransfer.same pr fuel attempts mode (jobs stages) pub after ok
  have hit : (history (WhirRepresentative.step k) q checked w).1 = .inr (some (a,p,o)) := by
    rw [done,eq]
    exact (done q _).mp completed
  have got : Joint (index := index) pow18 pr q fuel attempts stages ctx left right l r checked w a p o :=
    good w (fun hx => outside (.inl hx)) a p o hit
  have he : (run checked (shared w)).run.2 = (run prog (shared w)).run.2 := congrArg Prod.snd eq
  dsimp only [Joint] at got ⊢
  unfold oldAt at got
  rw [frozen q he] at got
  simp only [Closes,WhirLiftFreeze.Result,WhirGkrBooks.Located,
    WhirDeltaParent.Observed,logs q he,cache_same q he] at got ⊢
  exact got

end
end FormalProof4FHE.HasteBoots.WhirStageAcceptance
