module
public import FormalProof4FHE.HasteBoots.WhirCausalExtraction
public import FormalProof4FHE.HasteBoots.WhirMachineTransfer

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalVerifier
open WhirActiveSchedule (Inputs readers)
open WhirHistorySchedule (schedule)
open WhirAuxFork (Parent)
open scoped Classical
noncomputable section
open MeasureTheory
open WhirDynamicSchedule (build)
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

open WhirConcreteDomain (geometry)
variable (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel : ℕ)
variable {index : ℕ} (attempts : ℕ) (mode : Prelude br ks index k)
    (stages : Parent → WhirLiftTerminal.Stage br ks n m k) (ctx : Digest)

def budget (q n gl gr b f g : ℕ) :=
  WhirGateTransfer.budget q n + WhirCacheAgreement.risk q + (q : ENNReal) * (1 / 2^174) +
    WhirGkrBooks.risk q (LiftWhirAndGkr.bjListSize b f) (LiftWhirAndGkr.bjListSize b f) +
    (cost q gl b + cost q gr b) + WhirCausalExtraction.scaled q g

/-- The ledger constraint is automatic for any unsigned 64-bit count. -/
theorem ledger_u64 {q n : ℕ} (hq : q ≤ 2^46) (hn : n < 2^64) :
    q * n ≤ 2^140 :=
  (Nat.mul_le_mul hq hn.le).trans (by decide +kernel)

/-- The original separate limits imply the joint ledger budget. -/
theorem ledger_limit {q n : ℕ} (hq : q ≤ 2^46) (hn : n ≤ 2^48) :
    q * n ≤ 2^140 :=
  ledger_u64 hq (hn.trans_lt (by decide +kernel))

set_option exponentiation.threshold 512 in
/-- Conservative bound for the 19-bit lift with one fold bit.
The gate budget still includes the legacy auxiliary-chain allowance. -/
theorem withStages (g : ℕ) (grind : 17 ≤ g) (hq : q ≤ 2^46) (hn : q * n ≤ 2^140)
    (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) : budget q n gl gr 19 1 g + (q : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 := by
  let fees (x y : ℕ) :=
    WhirGateTransfer.budget x y + WhirCacheAgreement.risk x + (x : ENNReal) * (1 / 2^174) +
      (x : ENNReal) * (1 / 2^171) + WhirCausalExtraction.cost 17 + (x : ENNReal) * (1 / 2^133)
  have cap : fees (2^46) (2^94) ≤ 1 / (2 : ENNReal)^81 := by
    unfold fees WhirGateTransfer.budget WhirLedgerTransfer.budget WhirBatchBridge.budget
      WhirLedgerCandidates.cost WhirPriorScalars.rate WhirCacheAgreement.risk WhirCausalExtraction.cost
    have nz : (WhirParameters.goldExt4Size : ENNReal) ≠ 0 :=
      by exact_mod_cast (by decide +kernel : WhirParameters.goldExt4Size ≠ 0)
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
      ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
    norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]
  have mono : fees q n ≤ fees (2^46) (2^94) := by
    unfold fees WhirGateTransfer.budget WhirLedgerTransfer.budget WhirBatchBridge.budget
      WhirLedgerCandidates.cost WhirPriorScalars.rate WhirCacheAgreement.risk
    have regroup (x y : ℕ) :
        (x : ENNReal) * (↑(2^33 * y : ℕ) / WhirParameters.goldExt4Size) =
          ↑(2^33 * (x * y) : ℕ) / (WhirParameters.goldExt4Size : ENNReal) := by
      rw [← mul_div_assoc, ← Nat.cast_mul, Nat.mul_left_comm]
    rw [regroup q n,regroup (2^46) (2^94)]
    have joint : q * n ≤ 2^46 * 2^94 := hn
    gcongr
  refine le_trans ?_ (mono.trans cap)
  unfold budget fees
  rw [add_assoc _ (WhirGkrBooks.risk ..) (cost q gl 19 + cost q gr 19)]
  refine add_le_add ?_ le_rfl
  exact add_le_add (add_le_add le_rfl (WhirLiftFreeze.numeric q gl gr (hq.trans (by decide)) hl hr))
    ((WhirCausalExtraction.scaled_le q g).trans (add_le_add le_rfl (ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add_left grind 67)) _)))

theorem numeric (g : ℕ) (grind : 17 ≤ g) (hq : q ≤ 2^46) (hn : q * n ≤ 2^140)
    (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) : budget q n gl gr 19 1 g ≤ 1 / 2^81 :=
  le_trans le_self_add (withStages q g grind hq hn hl hr)

variable (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)

def setup :=
  let pub := publicData ctx (registered (design (jobs stages)))
  let l := WhirNonceOffsets.initial pr pub
  let sc := schedule (readers k (WhirRepresentative.empty (geometry pow18))) pr pub l
    (@OracleProgramMachine.step (Option (WhirForkVerifier.Result k))) q
  build pr l sc

def tail (a : Parent) (p : Wire k) (o : Output k) :=
  let pub := publicData ctx (registered (design (jobs stages)))
  let data := stage pub a p o.batch o.lin o.fold
  WhirContinuation.check (WhirFinalPath.Setup.build q (setup pow18 pr q stages ctx))
    fuel (inst pub a p data o.beta) data o.beta o.eta o.post p.proof o.table

open WhirForkExecution (Check)
open WhirMachineTransfer (original passes loss)
open WhirLocalMachine (enforce)

def program :=
  original pr fuel attempts mode (jobs stages)
    (publicData ctx (registered (design (jobs stages)))) (tail pow18 pr q fuel stages ctx)

/-- All words and openings come from the accepted execution. -/
def Report (prog : Check (WhirForkVerifier.Result k)) (w : World)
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
      (stages a).right (e.base 0) (e.base 2)

def Guarantee (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode stages ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ w ∉ exc, ∀ a p o,
      (history (WhirRepresentative.step k) q prog w).1 = .inr (some (a,p,o)) →
        Report (index := index) pow18 pr q fuel attempts stages ctx left right prog w a p o

/-- The same accepted execution supplies all four source witnesses.
The cache is the one used for the extraction report. -/
def RoundReport (prog : Check (WhirForkVerifier.Result k)) (w : World)
    (a : Parent) (p : Wire k) (o : Output k) :=
  let pub := publicData ctx (registered (design (jobs stages)))
  let z := geometry pow18
  let c := WhirMerkleCache.cache (@OracleProgramMachine.step (Option (WhirForkVerifier.Result k))) prog q w
  ∃ r, (OracleProgram.run (WhirRepresentative.run pr pub q fuel
    (WhirRepresentative.empty z) a p o) (WhirSharedMachine.shared w)).run.1 = some r ∧
    WhirRoundChain.Chain pr pub z q w c a p o r

def Joint (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode stages ctx
  ∃ exc : Set World, law exc ≤ bound ∧
    ∀ w ∉ exc, ∀ a p o,
      (history (WhirRepresentative.step k) q prog w).1 = .inr (some (a,p,o)) →
        Report (index := index) pow18 pr q fuel attempts stages ctx left right prog w a p o ∧
        RoundReport pow18 pr q fuel stages ctx prog w a p o

theorem project {bound : ENNReal}
    (joint : Joint pow18 pr q fuel attempts mode stages ctx left right bound) :
    Guarantee pow18 pr q fuel attempts mode stages ctx left right bound := by
  obtain ⟨e,se,good⟩ := joint
  exact ⟨e,se,fun w hw a p o done => (good w hw a p o done).1⟩

theorem logged (link : WhirTerminalMachine.Logged pr fuel attempts mode (jobs stages)) (hq : q ≤ 2^46) :
    Joint pow18 pr q fuel attempts mode stages ctx left right
      (budget q n gl gr b f (if pow18 then 18 else 17)) := by
  let pub := publicData ctx (registered (design (jobs stages)))
  let boot := WhirMultiplicity.prepare (registered (design (jobs stages)))
    (WhirLookupRegistration.before pr fuel attempts br ks mode)
  obtain ⟨e,se,he⟩ := WhirLiftFreeze.machine pr fuel attempts mode stages ctx q
    (tail pow18 pr q fuel stages ctx) left right link (WhirContinuation.markers (k := k) ctx)
    (setup pow18 pr q stages ctx) (hq.trans (by decide))
  obtain ⟨f,sf,hf⟩ := WhirCausalExtraction.priced pr pub (geometry pow18) q fuel boot hq
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro w outside a p o done
  obtain ⟨evidence,r,hit,chain⟩ := hf w (fun h => outside (.inr h)) a p o done
  exact ⟨he w (fun h => outside (.inl h)) a p o done evidence,r,hit.2,chain⟩

theorem joint (link : Link pr fuel attempts mode (jobs stages)) (hq : q ≤ 2^46) :
    Joint pow18 pr q fuel attempts mode stages ctx left right
      (budget q n gl gr b f (if pow18 then 18 else 17)) :=
  logged pow18 pr q fuel attempts mode stages ctx left right
    (WhirTerminalMachine.of_link _ _ _ _ _ link) hq

theorem linked (link : Link pr fuel attempts mode (jobs stages)) (hq : q ≤ 2^46) :
    Guarantee pow18 pr q fuel attempts mode stages ctx left right
      (budget q n gl gr b f (if pow18 then 18 else 17)) :=
  project pow18 pr q fuel attempts mode stages ctx left right
    (joint pow18 pr q fuel attempts mode stages ctx left right link hq)

/-- The original program keeps its query budget when the finite
certificate holds. No extra replay is included in its history. -/
theorem certified
    (cert : WhirPreludeCases.Certificate pr fuel attempts mode (jobs stages))
    (hq : q ≤ 2^46) :
    Guarantee pow18 pr q fuel attempts mode stages ctx left right
      (budget q n gl gr b f (if pow18 then 18 else 17)) :=
  WhirCausalVerifier.linked pow18 pr q fuel attempts mode stages ctx left right
    (fun w _ => (WhirPreludeCases.exact_link _ _ _ _ _).mp cert w trivial) hq

/-- The checked prelude needs no external alignment hypothesis.
Its query budget includes the two proof-side replays. -/
theorem machine (hq : q ≤ 2^46) :
    Guarantee pow18 pr q fuel attempts
      (WhirPreludeAudit.checked pr fuel attempts mode (jobs stages)) stages ctx left right
      (budget q n gl gr b f (if pow18 then 18 else 17)) :=
  WhirCausalVerifier.linked pow18 pr q fuel attempts _ stages ctx left right
    (WhirPreludeAudit.linked _ _ _ _ _) hq

/-- The local check preserves the original prelude's oracle calls. -/
theorem localMachine (hq : q ≤ 2^46) :
    Guarantee pow18 pr q fuel attempts
      (enforce pr fuel attempts mode (jobs stages)) stages ctx left right
      (budget q n gl gr b f (if pow18 then 18 else 17)) :=
  linked pow18 pr q fuel attempts _ stages ctx left right
    (WhirLocalMachine.linked pr fuel attempts mode (jobs stages)) hq

open WhirPrefixCongruence (done logs frozen cache_same)
open OracleProgram (run)
open WhirSharedMachine (shared)

/-- The unmodified pipeline only incurs extra loss on accepted runs
where the local prelude check fails. -/
theorem jointUnchanged (hq : q ≤ 2^46) :
    Joint pow18 pr q fuel attempts mode stages ctx left right
      (budget q n gl gr b f (if pow18 then 18 else 17) +
        law (loss pr q fuel attempts mode (jobs stages)
          (publicData ctx (registered (design (jobs stages)))) (tail pow18 pr q fuel stages ctx))) := by
  obtain ⟨e,sz,good⟩ := joint pow18 pr q fuel attempts
    (enforce pr fuel attempts mode (jobs stages)) stages ctx left right
    (WhirLocalMachine.linked pr fuel attempts mode (jobs stages)) hq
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
  obtain ⟨got,chain⟩ := good w (fun hx => outside (.inl hx)) a p o hit
  change Report (index := index) pow18 pr q fuel attempts stages ctx left right checked w a p o at got
  change RoundReport pow18 pr q fuel stages ctx checked w a p o at chain
  have he : (run checked (shared w)).run.2 = (run prog (shared w)).run.2 := congrArg Prod.snd eq
  refine ⟨?_,?_⟩
  · dsimp only [Report] at got ⊢
    unfold oldAt at got
    rw [frozen q he] at got
    simp only [WhirLiftFreeze.Result,WhirGkrBooks.Located,
      WhirDeltaParent.Observed,logs q he,cache_same q he] at got ⊢
    exact got
  · dsimp only [RoundReport] at chain ⊢
    rw [cache_same q he] at chain
    exact chain

theorem unchanged (hq : q ≤ 2^46) :
    Guarantee pow18 pr q fuel attempts mode stages ctx left right
      (budget q n gl gr b f (if pow18 then 18 else 17) +
        law (loss pr q fuel attempts mode (jobs stages)
          (publicData ctx (registered (design (jobs stages)))) (tail pow18 pr q fuel stages ctx))) :=
  project pow18 pr q fuel attempts mode stages ctx left right
    (jointUnchanged pow18 pr q fuel attempts mode stages ctx left right hq)

theorem jointLocalBound (l : Source br gl rl 18 228 19 1) (r : Source ks gr rr 18 228 19 1)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    Joint pow18 pr q fuel attempts
      (enforce pr fuel attempts mode (jobs stages)) stages ctx l r (1 / 2^81) := by
  obtain ⟨e,sz,ok⟩ := joint pow18 pr q fuel attempts
    (enforce pr fuel attempts mode (jobs stages)) stages ctx l r
    (WhirLocalMachine.linked pr fuel attempts mode (jobs stages)) hq
  exact ⟨e,sz.trans (numeric q _ (by cases pow18 <;> decide) hq hn hl hr),ok⟩

theorem localBound (l : Source br gl rl 18 228 19 1) (r : Source ks gr rr 18 228 19 1)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    Guarantee pow18 pr q fuel attempts
      (enforce pr fuel attempts mode (jobs stages)) stages ctx l r (1 / 2^81) := by
  obtain ⟨e,sz,ok⟩ := localMachine pow18 pr q fuel attempts mode stages ctx l r hq
  exact ⟨e,sz.trans (numeric q _ (by cases pow18 <;> decide) hq hn hl hr),ok⟩

end
end FormalProof4FHE.HasteBoots.WhirCausalVerifier
