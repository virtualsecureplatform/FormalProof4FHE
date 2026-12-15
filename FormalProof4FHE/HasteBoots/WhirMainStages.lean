module
public import FormalProof4FHE.HasteBoots.WhirStageAudit
public import FormalProof4FHE.HasteBoots.WhirMainInner

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainStages
open WhirGoldFour (K)
open WhirStageReader (Spec Message Package stages planAt)
open WhirMainInner (Readers Batch Inner schedule node)
open WhirMainFold (Chain)
open WhirMultiProof (Quartic extValue)
open WhirStageWire (vec frame ext decode decode_frame)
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

def tailCodec := vec 228 (fun _ => ext)
def tailTag := utf8 "LiftWHIR VEIL ZK combined tail v1"
def tailOf (suffix : Input) (i : Fin 228) :=
  extValue (decode tailCodec suffix i)

theorem decoded (prior : Input) (raw : Fin 228 → Quartic) :
    tailOf (prior ++ frame tailCodec tailTag raw) = fun i => extValue (raw i) := by
  funext i
  exact congrArg (fun v : tailCodec.Val => extValue (v i)) (decode_frame tailCodec tailTag prior raw)

def opening {p : ℕ} (spec : Spec p r) (msg : Message spec) (pr : Digest) : Batch :=
  let d := read spec pr (pre spec msg)
  ⟨compress d.pkt.weights d.beta,d.alpha,
    unblind (d.init + mix (masked d) msg.out.fold.xs) msg.rhs,
    msg.out.first.2,msg.out.second.2,tailOf msg.suffix⟩

variable {bits : ℕ} (grind : bits = 17 ∨ bits = 18) (reader : Readers S R q)

/-- A four-round trace of the corrected word replaces the inner polynomial witness. -/
def Conclusion (b : Branch c data cfg) (src : Source s g r 18 228 19 1)
    (pr : Digest) (step : S → OracleMachine.Command S R) (start : S)
    (index : ℕ) (u : World) (comm : Commitments) (a aux : Memory) :=
  let msg := b.payload
  let pre := pre cfg msg
  let d := read cfg pr pre
  let pos := place (cfg.book.parts cfg.j) b.reg msg.values
  ∃ par first final, Located pr step start q index u comm c par first final ∧
    (src.desc par = schema data → src.layout par = publicLayout (cfg.book.parts cfg.j) b.reg →
    (child pr par u).input <+: msg.head ++ rowFrame cfg.shape msg.values →
    Pads d a → d.word = words (src.groups par) 19 1 (cache step start q u) →
    Chain step start q (schedule pr grind reader) u (node pr grind reader (opening cfg msg pr)) →
    ∃ vals tails, Measured 18 (compress d.pkt.weights d.beta) d.alpha (unmasked d) vals tails ∧
      Identity c data (tables c data (lift b) (physical c data (lift b) pos vals)) a aux)

theorem discharge (draws : WhirStageAudit.Draws pr fuel cfg b.payload u (history step q start u).2)
    (h : Recovered b src pr step start q index u comm a aux)
    (good : ∀ x, Chain step start q (schedule pr grind reader) u (node pr grind reader x) → Inner x) :
    Conclusion grind reader b src pr step start index u comm a aux := by
  obtain ⟨par,fst,last,loc,ok⟩ := WhirStageAudit.recover draws h
  exact ⟨par,fst,last,loc,fun desc layout pref pads word run =>
    ok desc layout pref pads word (good (opening cfg b.payload pr) run)⟩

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
open WhirJointBatch (main)
open WhirStageAudit (audit Certificate missed)
open WhirMachineTransfer (loss)
open WhirCausalVerifier (tail)
open WhirRepresentative (step)
open WhirLocalMachine (enforce)
variable {index pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel attempts : ℕ)
    (mode : Prelude br ks index k) (packets : Parent → Package l z br ks n m k) (ctx : Digest)
    (left : Source br gl rl 18 228 19 1) (right : Source ks gr rr 18 228 19 1)

abbrev Machine (k q : ℕ) := Readers (WhirForkExecution.Check (WhirForkVerifier.Result k))
  (Option (WhirForkVerifier.Result k)) q

variable (x y : Machine k q)

theorem bits (pow18 : Bool) : (if pow18 then 18 else 17 : ℕ) = 17 ∨
    (if pow18 then 18 else 17 : ℕ) = 18 := by cases pow18 <;> simp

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
    Conclusion (bits pow18) x (packets a).left left pr machineStep prog index w i.commitments (e.base 0) (e.base 1) ∧
    Conclusion (bits pow18) y (packets a).right right pr machineStep prog index w i.commitments (e.base 0) (e.base 2)

def Guarantee (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ u ∉ exc, ∀ a p (o : Output k),
      (history (step k) q prog u).1 = .inr (some (a,p,o)) →
      Report (index := index) l z pow18 pr q fuel attempts packets ctx left right x y prog u a p o ∧
      WhirStageAudit.Pair l z pr fuel packets a u (history (step k) q prog u).2

def charge (q : ℕ) :=
  (q : ENNReal) * (1 / 2^166) + ((q+1 : ℕ) : ENNReal) * (7 / 2^131)

theorem numeric (hq : q ≤ 2^46) :
    (1 / 2^81 : ENNReal) + (charge q + charge q) ≤ 1 / 2^80 := by
  have cap : charge q ≤ charge (2^46) := by unfold charge; gcongr
  refine (add_le_add le_rfl (add_le_add cap cap)).trans ?_
  unfold charge
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  norm_num

theorem combine {bound total : ENNReal}
    (cap : bound + (charge q + charge q) ≤ total)
    (ok : WhirStageAudit.Guarantee l z pr fuel attempts mode packets pow18 q ctx left right bound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y total := by
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  obtain ⟨e,se,he⟩ := ok
  obtain ⟨f,sf,hf⟩ := WhirMainInner.sound pr (bits pow18) x (step k) prog
  obtain ⟨j,sj,hj⟩ := WhirMainInner.sound pr (bits pow18) y (step k) prog
  refine ⟨e ∪ (f ∪ j),(measure_union_le _ _).trans
    ((add_le_add se ((measure_union_le _ _).trans (add_le_add sf sj))).trans cap),?_⟩
  intro w out a p o hit
  simp only [Set.mem_union,not_or] at out
  obtain ⟨ne,nf,nj⟩ := out
  obtain ⟨rep,dl,dr⟩ := he w ne a p o hit
  refine ⟨?_,dl,dr⟩
  obtain ⟨seen,cl,cr,metadata,i,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,hl,hr⟩ := rep
  exact ⟨seen,cl,cr,metadata,i,eq,term,zero,corr,sepL,sepR,v,vl,vr,sound,resL,resR,
    discharge (bits pow18) x dl hl (hf w nf),discharge (bits pow18) y dr hr (hj w nj)⟩

theorem localBound
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts mode packets)
        (WhirLiftTerminal.jobs (stages l z packets))) packets ctx left right x y (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts _ packets ctx left right x y (numeric q hq)
    (WhirStageAudit.localBound l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr)

theorem original
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (prior : WhirPreludeCases.Certificate pr fuel attempts mode (WhirLiftTerminal.jobs (stages l z packets)))
    (draws : Certificate l z pr fuel attempts mode packets) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y (numeric q hq)
    (WhirStageAudit.original l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr prior draws)

theorem unchanged
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y
      (1 / 2^80 +
        law (loss pr q fuel attempts mode (jobs (stages l z packets))
          (publicData ctx (registered (design (jobs (stages l z packets)))))
          (tail pow18 pr q fuel (stages l z packets) ctx)) +
        law (missed l z pr fuel attempts mode packets pow18 q ctx)) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y (by
    rw [add_right_comm _ _ (charge q + charge q),add_right_comm (1 / 2^81 : ENNReal)]
    exact add_le_add (add_le_add (numeric q hq) le_rfl) le_rfl)
    (WhirStageAudit.unchanged l z pr fuel attempts mode packets pow18 q ctx left right
      dl dr hq hn hl hr fl fr)

end
end FormalProof4FHE.HasteBoots.WhirMainStages
