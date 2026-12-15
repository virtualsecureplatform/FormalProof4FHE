module
public import FormalProof4FHE.HasteBoots.WhirGroupBudget

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirWireAudit
noncomputable section
open WhirStageReader (Spec Package stages planAt)
open WhirMainStages (Machine bits)
open WhirRootRegistration (Registry source first second packets)
open WhirAddressIdentity (Proven prove)
open WhirRowAddress (addresses Execution)
open WhirUniqueScalar (risk)
open WhirGkrExecution (muTag)
open WhirLiftCache (Groups)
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
    (mode : Prelude br ks index k) (reg : Registry l z br ks n m k) (ctx : Digest)
    (lg : Digest → Groups gl rl) (rg : Digest → Groups gr rr)

variable (x y : Machine k q) (lc rc : Digest)

open WhirRootRegistration (root)
open WhirForkExecution (Check Passed next split)
open WhirWirePrelude (extend localMode machine)
open WhirMerkleCache (cache)
open WhirPacketMass (logOf)
open WhirPreludeCases (tape)

variable (wl : (a : Parent) → WhirMainWire.Wire (lg (root a)))
    (wr : (a : Parent) → WhirMainWire.Wire (rg (root a)))

def checks (a : Parent) : Check Unit :=
  let pkg := packets reg a
  next (WhirMainWire.verify lc fuel pr (bits pow18) x _ pkg.left.payload _ (wl a)) fun _ =>
    WhirMainWire.verify rc fuel pr (bits pow18) y _ pkg.right.payload _ (wr a)

def prog :=
  machine pr fuel attempts mode
    (checks l z pow18 pr q fuel reg lg rg x y lc rc wl wr) l z (packets reg) pow18 q ctx

def binding (a : Parent) (old : WhirMultiProof.Cache) :=
  let pkg := packets reg a
  WhirMainWire.Bound lc pr _ pkg.left.payload _ (wl a) old ∧
    WhirMainWire.Bound rc pr _ pkg.right.payload _ (wr a) old

/-- Replay the completed digest log. Release only a finished result with
both registered words and both masks equal to the cache interpretation. -/
def release (obs : List Observation) : Option (WhirForkVerifier.Result k) :=
  let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
  match (history (step k) q run (tape obs)).1 with
  | .inr (some out) =>
    if binding l z pr reg lg rg lc rc wl wr out.1 (cache (step k) run q (tape obs))
    then some out else none
  | _ => none

theorem release_iff (w : World) (a : Parent) (p : Wire k) (o : Output k) :
    let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
    release l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr (logOf (step k) run q w) = some (a,p,o) ↔
      (history (step k) q run w).1 = .inr (some (a,p,o)) ∧
        binding l z pr reg lg rg lc rc wl wr a (cache (step k) run q w) := by
  intro run
  obtain ⟨hist,same⟩ := WhirMerkleCache.stable (step k) run (le_refl q) w _
    (WhirPacketMass.restore (step k) run q w)
  unfold release
  dsimp only
  rw [hist,same]
  cases (history (step k) q run w).1 with
  | inl _ => simp
  | inr v =>
    cases v with
    | none => simp
    | some out =>
      change (if binding l z pr reg lg rg lc rc wl wr out.1 (cache (step k) run q w)
        then some out else none) = some (a,p,o) ↔ _
      simp only [Sum.inr.injEq,Option.some.injEq]
      split_ifs with h
      · simp only [Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨rfl,h⟩
        · exact And.left
      · constructor
        · intro no
          contradiction
        · rintro ⟨rfl,ok⟩
          exact (h ok).elim

theorem receipts (w : World) (a : Parent) (p : Wire k) (o : Output k)
    (ok : let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
          release l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr (logOf (step k) run q w) = some (a,p,o)) :
    let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
    Execution (step k) run w lc fuel pr (bits pow18) x _ (packets reg a).left.payload
      (addresses (lg (root a))) ∧
    Execution (step k) run w rc fuel pr (bits pow18) y _ (packets reg a).right.payload
      (addresses (rg (root a))) := by
  obtain ⟨hit,left,right⟩ := (release_iff l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w a p o).mp ok
  have pass := WhirWirePrelude.accepted pr fuel attempts mode
    (checks l z pow18 pr q fuel reg lg rg x y lc rc wl wr) l z (packets reg) pow18 q ctx a p o hit
  obtain ⟨_,one,two⟩ := split pass
  exact ⟨WhirMainWire.execution (step k) _ w lc fuel pr (bits pow18) x _ _ _ (wl a) left one,
    WhirMainWire.execution (step k) _ w rc fuel pr (bits pow18) y _ _ _ (wr a) right two⟩

/-- Parameterize the witness quantifier so replay can preserve the
specific polynomial and memory data used for every check. -/
def reportVia (select : ∀ {f : WhirEtaTransfer.Frame}, (Extraction f → Prop) → Prop)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (w : World)
    (a : Parent) (p : Wire k) (o : Output k) :=
  let packets := packets reg
  let left := source (first reg) (fun par => lg par.aux)
  let right := source (second reg) (fun par => rg par.aux)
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
  (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
  select (fun e : Extraction (P.frame aux.first.toConfig) =>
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
    Proven (packets a).left pr machineStep prog q index w i.commitments (e.base 0) (e.base 1) ∧
    Proven (packets a).right pr machineStep prog q index w i.commitments (e.base 0) (e.base 2))

/-- The same extraction witnesses all circuit checks and both circuit identities. -/
def ExtractionReport (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (w : World)
    (a : Parent) (p : Wire k) (o : Output k) :=
  reportVia (index := index) l z pow18 pr q reg ctx lg rg (fun P => Exists P) prog w a p o

/-- Terminal observations and both GKR traces can be recovered before
invoking any extraction bound. -/
def Report (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (w : World)
    (a : Parent) (p : Wire k) (o : Output k) :=
  let stages := stages l z (packets reg)
  let machineStep := @OracleProgramMachine.step (Option (WhirForkVerifier.Result k))
  Seen pr fuel w (history machineStep q prog w).2 (jobs stages a) ∧
  Checked pr fuel attempts w (history machineStep q prog w).2 (design (jobs stages) a).left ∧
  Checked pr fuel attempts w (history machineStep q prog w).2 (design (jobs stages) a).right ∧
  ExtractionReport (index := index) l z pow18 pr q reg ctx lg rg prog w a p o

/-- Both main checks finish inside the primary log. Repeated groups
consume separate observations even when their digests coincide. -/
theorem command_floor (w : World) (a : Parent) (p : Wire k) (o : Output k)
    (ok : let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
          release l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr (logOf (step k) run q w) = some (a,p,o)) :
    (gl + gr) * 21 + 40 ≤ q := by
  have hit := ((release_iff l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w a p o).mp ok).1
  have pass := WhirWirePrelude.accepted pr fuel attempts mode
    (checks l z pow18 pr q fuel reg lg rg x y lc rc wl wr) l z (packets reg) pow18 q ctx a p o hit
  obtain ⟨_,_,_,left,right,len⟩ := WhirGroupBudget.parts pass
  have cost := (Nat.add_le_add (WhirGroupBudget.branch left) (WhirGroupBudget.branch right)).trans
    (len.trans (OracleMachineExposure.log_length_le _ _ _ _))
  omega

/-- The two circuit identities use the same extracted memory as the GKR
and lookup conclusions. All four main rounds are charged to the machine. -/
theorem localBound
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
    ∃ exc : Set World, law exc ≤ 1 / 2^80 ∧
      ∀ w ∉ exc, ∀ a p (o : Output k),
        release l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr (logOf (step k) run q w) = some (a,p,o) →
        Report (index := index) l z pow18 pr q fuel attempts reg ctx lg rg run w a p o ∧
          WhirStageAudit.Pair l z pr fuel (packets reg) a w (history (step k) q run w).2 := by
  by_cases fit : (gl + gr) * 21 + 40 ≤ q
  case neg =>
    intro run
    refine ⟨∅,by simp,?_⟩
    intro w _ a p o ok
    exact (fit (command_floor l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
      w a p o ok)).elim
  have hl : gl ≤ 2^64 := by omega
  have hr : gr ≤ 2^64 := by omega
  let check := checks l z pow18 pr q fuel reg lg rg x y lc rc wl wr
  obtain ⟨exc,sz,sound⟩ := WhirProbeAudit.localBound l z pow18 pr q fuel attempts (extend mode check)
    reg ctx lg rg x y lc rc hq hn hl hr fl fr
  intro run
  refine ⟨exc,sz,?_⟩
  intro w out a p o ok
  have hit := ((release_iff l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w a p o).mp ok).1
  obtain ⟨left,right⟩ := receipts l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w a p o ok
  obtain ⟨rep,pair⟩ := sound w out a p o hit
  obtain ⟨seen,cl,cr,metadata,e,eq,term,zero,corr,sepL,sepR,v,vl,vr,safe,resL,resR,ol,oright⟩ := rep
  exact ⟨⟨seen,cl,cr,metadata,e,eq,term,zero,corr,sepL,sepR,v,vl,vr,safe,resL,resR,
    ol left,oright right⟩,pair⟩

end
end FormalProof4FHE.HasteBoots.WhirWireAudit
