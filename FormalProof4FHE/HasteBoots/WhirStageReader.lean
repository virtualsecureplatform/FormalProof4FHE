module
public import FormalProof4FHE.HasteBoots.WhirStageAllocation

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageReader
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

variable {s br ks : Setup} {n m k g r t p q index : ℕ} {sh : Shape}
    {S R : Type} {step : S → OracleMachine.Command S R} {start : S}
    {pr : Digest} {u : World} {comm : Commitments}

/-- The shape and both byte counts are fixed before sampling. The reader
supplies gamma, beta, the row data, padding and the DEEP data. Its packet
and offset are overwritten by the decoded packet and public offset. -/
structure Spec (p r : ℕ) where
  shape : Shape
  t : ℕ
  book : Book shape p r t
  j : Fin (t+1)
  plain : (book.parts j).transpose = id
  alloc : ∀ j i, Allocated (book.parts j) i
  off : ℕ
  cap : off + 4 ≤ WhirStageWeights.usable
  headBytes : ℕ
  middleBytes : ℕ
  gamma : Input → K
  base : Input → Batch r t

variable (spec : Spec p r)

def gpSize := spec.headBytes + size (rows spec.shape) rowTag
def bpSize (pr : Digest) :=
  gpSize spec + stride pr tag + size (crosses spec.shape) crossTag
def lengthAt (pr : Digest) :=
  bpSize spec pr + stride pr betaTag + spec.middleBytes

def read (pr : Digest) (pre : Input) : Batch r spec.t :=
  { spec.base pre with
    offset := spec.off
    pkt := assemble spec.book (decode (rows spec.shape) (pre.take (gpSize spec)))
      (decode (crosses spec.shape) (pre.take (bpSize spec pr))) (spec.gamma pre) }

def planAt (pr : Digest) := asPlan spec.book spec.j (lengthAt spec pr) (read spec pr)

structure Message where
  head : Input
  values : (rows spec.shape).Val
  cross : (crosses spec.shape).Val
  middle : Input
  suffix : Input
  out : Trace r
  rhs : K
  headLen : head.length = spec.headBytes
  midLen : middle.length = spec.middleBytes

variable (msg : Message spec)

def pre := msg.out.beta.1 ++ msg.middle
def check := mask spec.book spec.alloc spec.off spec.cap msg.values msg.cross
  msg.out.gamma.2 msg.out.beta.2 msg.out.fold.xs msg.rhs

def Sampled (pr : Digest) (u : World) (log : List Observation) :=
  ∃ fuel, Passed u log (WhirStageExecution.run pr fuel msg.head msg.values msg.cross
    msg.middle msg.suffix r) msg.out

/-- Locate both public frames from the bytes available before row folding. -/
theorem frameCuts {log : List Observation} (run : Sampled spec msg pr u log) :
    (pre spec msg).length = lengthAt spec pr ∧
    (pre spec msg).take (gpSize spec) = msg.head ++ rowFrame spec.shape msg.values ∧
    (pre spec msg).take (bpSize spec pr) =
      msg.out.gamma.1 ++ crossFrame spec.shape msg.cross ∧
    msg.out.gamma.1.length = gpSize spec + stride pr tag := by
  obtain ⟨fuel,ok⟩ := run
  obtain ⟨ga,be,_⟩ := receipts pr fuel msg.head msg.values msg.cross msg.middle msg.suffix ok
  obtain ⟨_,_,g,_,_⟩ := ga
  obtain ⟨_,_,b,_,_⟩ := be
  obtain ⟨gl,gt⟩ := WhirRowReplay.extension pr tag g
  obtain ⟨bl,bt⟩ := WhirRowReplay.extension pr betaTag b
  let gp := msg.head ++ rowFrame spec.shape msg.values
  let bp := msg.out.gamma.1 ++ crossFrame spec.shape msg.cross
  have lg : gp.length = gpSize spec := by
    unfold gp
    rw [List.length_append,rowFrame,frame_length,msg.headLen]
    rfl
  have lb : bp.length = bpSize spec pr := by
    change (msg.out.gamma.1 ++ crossFrame spec.shape msg.cross).length = _
    rw [List.length_append,crossFrame,frame_length,gl,lg]
    rfl
  change msg.out.gamma.1.length = gp.length + _ at gl
  change msg.out.beta.1.length = bp.length + _ at bl
  have short : gp.length ≤ msg.out.gamma.1.length := by omega
  have stepLen : gp.length ≤ bp.length :=
    short.trans (by simp [bp])
  have cut : (pre spec msg).take (bpSize spec pr) = bp := by
    rw [pre,← lb,List.take_append_of_le_length (by omega)]
    exact bt
  have back : (pre spec msg).take (gpSize spec) = gp := by
    have eq := congrArg (List.take gp.length) cut
    rw [List.take_take,min_eq_left (stepLen.trans_eq lb)] at eq
    rw [← lg,eq]
    unfold bp
    rw [List.take_append_of_le_length short]
    exact gt
  constructor
  · rw [pre,List.length_append,bl,lb,msg.midLen]
    rfl
  · exact ⟨back,cut,by rw [gl,lg]⟩

def parseStages (pr : Digest) (xs : Input) :
    Option ((rows spec.shape).Val × (crosses spec.shape).Val) := do
  let data ← parseFrame (rows spec.shape) rowTag ((xs.take (gpSize spec)).drop spec.headBytes)
  let cross ← parseFrame (crosses spec.shape) crossTag
    ((xs.take (bpSize spec pr)).drop (gpSize spec + stride pr tag))
  return (data,cross)

theorem parseStages_sampled {log : List Observation} (run : Sampled spec msg pr u log) :
    parseStages spec pr (pre spec msg) = some (msg.values,msg.cross) := by
  obtain ⟨_,back,cut,len⟩ := frameCuts spec msg run
  rw [parseStages,back,cut,← len,← msg.headLen,List.drop_left,List.drop_left,
    rowFrame,crossFrame,(parseFrame_iff _ _ _ _).mpr rfl,(parseFrame_iff _ _ _ _).mpr rfl]
  rfl

/-- A successful check of the two isolated frames determines the payload
used by the reader, even without any oracle draw hypotheses. -/
theorem checkedFrames (pr : Digest) (xs : Input)
    (data : (rows spec.shape).Val) (cross : (crosses spec.shape).Val)
    (ok : parseStages spec pr xs = some (data,cross)) :
    decode (rows spec.shape) (xs.take (gpSize spec)) = data ∧
    decode (crosses spec.shape) (xs.take (bpSize spec pr)) = cross := by
  cases ha : parseFrame (rows spec.shape) rowTag ((xs.take (gpSize spec)).drop spec.headBytes)
    <;> simp [parseStages,ha] at ok
  cases hb : parseFrame (crosses spec.shape) crossTag
      ((xs.take (bpSize spec pr)).drop (gpSize spec + WhirRowReplay.stride pr WhirLiftPhysical.tag))
    <;> simp [hb] at ok
  obtain ⟨rfl,rfl⟩ := ok
  have recover (c : Codec) (tag : Input) (ys : Input) (n : ℕ) (v : c.Val)
      (hit : parseFrame c tag (ys.drop n) = some v) : decode c ys = v := by
    have h := (parseFrame_iff c tag _ _).mp hit
    have eq := List.take_append_drop n ys
    rw [h] at eq
    rw [← eq,decode_frame]
  exact ⟨recover _ _ _ _ _ ha,recover _ _ _ _ _ hb⟩

theorem checkedPacket (pr : Digest) (xs : Input)
    (data : (rows spec.shape).Val) (cross : (crosses spec.shape).Val)
    (ok : parseStages spec pr xs = some (data,cross)) :
    (read spec pr xs).pkt = assemble spec.book data cross (spec.gamma xs) := by
  obtain ⟨h,g⟩ := checkedFrames spec pr xs data cross ok
  dsimp only [read]
  rw [h,g]

theorem parsed {log : List Observation} (run : Sampled spec msg pr u log)
    (gamma : spec.gamma (pre spec msg) = msg.out.gamma.2) :
    (pre spec msg).length = lengthAt spec pr ∧
    (read spec pr (pre spec msg)).pkt =
      assemble spec.book msg.values msg.cross msg.out.gamma.2 := by
  obtain ⟨len,back,cut,_⟩ := frameCuts spec msg run
  refine ⟨len,?_⟩
  dsimp only [read]
  rw [back,cut,gamma,rowFrame,crossFrame,decode_frame,decode_frame]

variable {c : WhirGkrLayout.Chain s n m} {data : WhirGkrTerminal.Data s}

structure Branch (c : WhirGkrLayout.Chain s n m) (data : WhirGkrTerminal.Data s)
    (cfg : Spec data.shape.extra r) where
  reg : Registration c data (cfg.book.parts cfg.j)
  payload : Message cfg

variable {cfg : Spec data.shape.extra r} (b : Branch c data cfg)
    (src : Source s g r 18 228 19 1)

def lift := construct (cfg.book.parts cfg.j) b.reg b.payload.values

def Recovered (pr : Digest) (step : S → OracleMachine.Command S R) (start : S) (q index : ℕ)
    (u : World) (comm : Commitments) (a aux : Memory) :=
  let msg := b.payload
  let pre := pre cfg msg
  let d := read cfg pr pre
  let pos := place (cfg.book.parts cfg.j) b.reg msg.values
  ∃ par first final, Located pr step start q index u comm c par first final ∧
    (src.desc par = schema data → src.layout par = publicLayout (cfg.book.parts cfg.j) b.reg →
    (child pr par u).input <+: msg.head ++ rowFrame cfg.shape msg.values →
    Sampled cfg msg pr u (history step q start u).2 →
    cfg.gamma pre = msg.out.gamma.2 → (cfg.base pre).beta = msg.out.beta.2 →
    Pads d a → d.word = words (src.groups par) 19 1 (cache step start q u) →
    WhirLiftBatch.inner 18 228 main.cert.A main.xs (compress d.pkt.weights d.beta) d.alpha
      (unblind (d.init + mix (masked d) msg.out.fold.xs) msg.rhs) msg.out.first.2 msg.out.second.2 →
    ∃ vals tails, Measured 18 (compress d.pkt.weights d.beta) d.alpha (unmasked d) vals tails ∧
      Identity c data (tables c data (lift b) (physical c data (lift b) pos vals)) a aux)

theorem recover {stage : Stage br ks n m k} {a aux : Memory} (domain : src.code = main)
    (entry : InLedger stage (check cfg b.payload).ts b.payload.rhs)
    (close : Closes stage src (planAt cfg pr) c data (lift b) pr step start q index u comm a aux) :
    Recovered b src pr step start q index u comm a aux := by
  obtain ⟨par,fst,last,loc,ok⟩ := close cfg.book cfg.j (lengthAt cfg pr) (read cfg pr)
    b.reg b.payload.values rfl domain rfl cfg.plain
  refine ⟨par,fst,last,loc,?_⟩
  intro desc layout pref run ga be pads word inner
  obtain ⟨len,pkt⟩ := parsed cfg b.payload run ga
  obtain ⟨fuel,h⟩ := run
  have eq := matching cfg.book cfg.alloc cfg.off cfg.cap b.payload.values b.payload.cross
    b.payload.out.gamma.2 b.payload.out.beta.2 b.payload.out.fold.xs b.payload.rhs
    (read cfg pr (pre cfg b.payload)) rfl pkt be
  unfold check at entry
  rw [eq] at entry
  exact ok desc layout b.payload.head b.payload.cross b.payload.middle b.payload.suffix fuel
    b.payload.out b.payload.rhs pref h len pkt be pads word entry inner

variable {pl pk gl gr rl rr : ℕ} (l : Spec pl rl) (z : Spec pk rr)

def resize {p' : ℕ} (h : p = p') : Spec p' r := h ▸ spec

theorem stable {p' : ℕ} (h : p = p') :
    planAt (resize spec h) pr = planAt spec pr := by
  subst p'
  rfl

structure Package (br ks : Setup) (n m k : ℕ) where
  job : WhirTerminalMachine.Job br ks n m k
  space : WhirStageAllocation.Space job
  leftWidth : pl = job.layout.left.data.shape.extra
  rightWidth : pk = job.layout.right.data.shape.extra
  left : Branch job.layout.plan.left job.layout.left.data (resize l leftWidth)
  right : Branch job.layout.plan.right job.layout.right.data (resize z rightWidth)

variable {l z} (pkg : Package l z br ks n m k)

def make : Stage br ks n m k :=
  WhirStageAllocation.build pkg.job pkg.space (check _ pkg.left.payload)
    (check _ pkg.right.payload) (lift pkg.left) (lift pkg.right)

variable (ls : Source br gl rl 18 228 19 1) (rs : Source ks gr rr 18 228 19 1)

theorem both {a bl bk : Memory} (dl : ls.code = main) (dr : rs.code = main)
    (hl : Closes (make pkg) ls (planAt l pr) _ _ (make pkg).left pr step start q index u comm a bl)
    (hr : Closes (make pkg) rs (planAt z pr) _ _ (make pkg).right pr step start q index u comm a bk) :
    Recovered pkg.left ls pr step start q index u comm a bl ∧
    Recovered pkg.right rs pr step start q index u comm a bk := by
  obtain ⟨el,er⟩ := WhirStageAllocation.installed pkg.job pkg.space (check _ pkg.left.payload)
    (check _ pkg.right.payload) (lift pkg.left) (lift pkg.right)
  rw [← stable l pkg.leftWidth] at hl
  rw [← stable z pkg.rightWidth] at hr
  exact ⟨recover pkg.left ls dl el hl,recover pkg.right rs dr er hr⟩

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
open WhirStageAcceptance (Bound)
open WhirMachineTransfer (loss)
open WhirCausalVerifier (tail)
open WhirRepresentative (step)
open WhirLocalMachine (enforce)
variable {index pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel attempts : ℕ)
    (mode : Prelude br ks index k) (packets : Parent → Package l z br ks n m k) (ctx : Digest)
    (left : Source br gl rl 18 228 19 1) (right : Source ks gr rr 18 228 19 1)

def stages (a : Parent) := make (packets a)

/-- The same extraction witnesses all circuit checks and both stage implications. -/
def Report (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (w : World)
    (a : Parent) (p : Wire k) (o : Output k) :=
  let stages := stages l z packets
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
    Recovered (packets a).left left pr machineStep prog q index w i.commitments (e.base 0) (e.base 1) ∧
    Recovered (packets a).right right pr machineStep prog q index w i.commitments (e.base 0) (e.base 2)

def Guarantee (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ u ∉ exc, ∀ a p (o : Output k),
      (history (step k) q prog u).1 = .inr (some (a,p,o)) →
      Report (index := index) l z pow18 pr q fuel attempts packets ctx left right prog u a p o

theorem combine (dl : left.code = main) (dr : right.code = main) {bound : ENNReal}
    (h : Bound pow18 pr q fuel attempts mode (stages l z packets) ctx left right
      (planAt l pr) (planAt z pr) bound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right bound := by
  obtain ⟨exc,sz,good⟩ := h
  refine ⟨exc,sz,?_⟩
  intro u ne a p o hit
  obtain ⟨seen,cl,cr,metadata,e,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,hl,hr⟩ :=
    good u ne a p o hit
  exact ⟨seen,cl,cr,metadata,e,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,
    both (packets a) left right dl dr hl hr⟩

theorem localBound
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts (enforce pr fuel attempts mode (jobs (stages l z packets)))
        packets ctx left right (1 / 2^81) :=
  combine l z pow18 pr q fuel attempts _ packets ctx left right dl dr
    (WhirStageAcceptance.localBound pow18 pr q fuel attempts mode (stages l z packets) ctx left right
      (planAt l pr) (planAt z pr) hq hn hl hr fl fr)

theorem certified
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (cert : WhirPreludeCases.Certificate pr fuel attempts mode (jobs (stages l z packets))) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right (1 / 2^81) :=
  combine l z pow18 pr q fuel attempts _ packets ctx left right dl dr
    (WhirStageAcceptance.certified pow18 pr q fuel attempts mode (stages l z packets) ctx left right
      (planAt l pr) (planAt z pr) hq hn hl hr fl fr cert)

theorem unchanged
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right
      (1 / 2^81 +
        law (loss pr q fuel attempts mode (jobs (stages l z packets))
          (publicData ctx (registered (design (jobs (stages l z packets)))))
          (tail pow18 pr q fuel (stages l z packets) ctx))) :=
  combine l z pow18 pr q fuel attempts _ packets ctx left right dl dr
    (WhirStageAcceptance.unchanged pow18 pr q fuel attempts mode (stages l z packets) ctx left right
      (planAt l pr) (planAt z pr) hq hn hl hr fl fr)

end
end FormalProof4FHE.HasteBoots.WhirStageReader
