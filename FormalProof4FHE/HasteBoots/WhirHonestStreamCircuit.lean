module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFeedback

@[expose] public section
/-! Recover the terminal, cubic gates and both GKR chains for an adaptively chosen verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamCircuit
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptivePlan (cost value charge)
open WhirHonestOuterRun (core reindex)
open WhirHonestNonceScope (Guarded)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (pre : Program X)
    (choose : X → Selection br ks index n m k)

open WhirHonestAdaptiveReport (config Gate Prepared prepared)
open WhirHonestAdaptiveDelta (Protected)
open WhirLiftTerminal (jobs)
open WhirTerminalMachine (design Logged)
open WhirGkrCircuit (registered Verified)

def valid (s : Selection br ks index n m k) (a : Parent) (o : Output k) :=
  let job := jobs s.stages
  let c := WhirMultiplicity.circuit (registered (design job) a)
  ∃ base : Fin 4 → WhirOtp.Memory,
    ((WhirGateLayout.terminal c (WhirGateLoop.result o.batch)).bind (base 0) (base 3)).Consistent ∧
    (∀ j, (c.equations j).value (base 0) (base 3) = 0) ∧
    WhirGateCubic.Correct c (base 0) (base 3) ∧
    Verified (design job a) (base 0) (base 1) (base 2)

private theorem generator (s : Selection br ks index n m k) :
    (config pow18 pr ctx q s.stages).w = WhirConcreteDomain.generator := rfl

omit [NeZero k] in
private theorem same (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))
    {g : ℕ} (c d : WhirOodBinding.Config 15 2 13 106 g) (eq : c.w = d.w) :
    Protected pr ctx q prog br ks index c = Protected pr ctx q prog br ks index d := by
  cases c
  cases d
  dsimp only at eq
  cases eq
  rfl

set_option maxHeartbeats 1000000 in
private theorem recover (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))
    (s ref : Selection br ks index n m k)
    (link : Logged pr s.fuel s.attempts s.mode (jobs s.stages))
    {w : World} {a : Parent} {p : Wire k} {o : Output k}
    (safe : Protected pr ctx q prog br ks index (config pow18 pr ctx q ref.stages) w)
    (pass : Prepared pr ctx q prog s w a p o)
    (gate : Gate pow18 pr ctx q prog s w a p o) : valid s a o := by
  let job := jobs s.stages
  let reg := registered (design job)
  let cfg := config pow18 pr ctx q s.stages
  rw [same (br := br) (ks := ks) (index := index) pr ctx q prog (config pow18 pr ctx q ref.stages) cfg
    ((generator pow18 pr ctx q ref).trans (generator pow18 pr ctx q s).symm)] at safe
  obtain ⟨head,tail⟩ := pass
  obtain ⟨_,e,eq,term,zero,ok⟩ := gate
  have conn := WhirTerminalMachine.logged_connected pr s.fuel s.attempts s.mode job link
  have agree := WhirGkrLink.agreement pr s.fuel s.attempts s.mode (design job) conn
  obtain ⟨bl,kl⟩ := WhirHonestAdaptiveDelta.separate pr ctx q prog br ks index cfg
    s.fuel s.attempts s.mode reg agree safe head tail e eq zero
  exact ⟨e.base,term,zero,ok,WhirGkrCircuit.verified (design job a) _ _ _ _ ok zero bl kl⟩

def price (pow18 : Bool) (q b n : ℕ) : ENNReal :=
  WhirHonestWideOpening.price pow18 q b n + q * (1 / 2^174)

set_option maxHeartbeats 1800000 in
theorem simultaneous (guard : Guarded pre) (hq : q ≤ 2^128) :
    ∃ e : Set World, law e ≤ price pow18 q b n ∧ ∀ w ∉ e,
      let s := choose (answer pre w)
      cost pre w + cost (core pow18 pr ctx b s) w ≤ q →
      Logged pr s.fuel s.attempts s.mode (jobs s.stages) →
      ∀ a p o, (history (step k) b (core pow18 pr ctx b s) w).1 = .inr (some (a,p,o)) →
        valid s a o := by
  let joint := program pow18 pr ctx q pre choose
  let ref := choose (answer pre (fun _ => 0))
  obtain ⟨e,se,he⟩ := WhirHonestWideOpening.machineWindow pow18 pr ctx q pre choose b guard hq
  obtain ⟨d,sd,hd⟩ := WhirHonestAdaptiveDelta.protect pr ctx q joint br ks index
    (config pow18 pr ctx q ref.stages)
  have num := sd.trans (WhirTopCircuit.numeric
    (WhirGkrCircuit.design (design (jobs ref.stages) WhirForkCache.fallback)) hq)
  refine ⟨e ∪ d,(measure_union_le _ _).trans (add_le_add se num),?_⟩
  rintro w out s short link a p o hit
  have exec := (WhirPrefixCongruence.done b _).mp hit
  rw [reindex pow18 pr ctx b q] at exec short
  have full : (history (step k) q (program pow18 pr ctx q pre choose) w).1 =
      .inr (some (a,p,o)) := by
    rw [WhirPrefixCongruence.done]
    let f := fun y => core pow18 pr ctx q (choose y)
    change cost (OracleProgram.bind pre f) w ≤ q ∧
      value (OracleProgram.bind pre f) w = some (a,p,o)
    rw [charge,WhirHonestAdaptivePlan.result]
    exact ⟨short,exec.2⟩
  have fit := WhirHonestWindowTrials.suffix pre q b
    (fun y => core pow18 pr ctx q (choose y)) w exec.1
  have gate := (he w (fun h => out (.inl h)) (.inr fit) a p o full).1
  exact recover pow18 pr ctx q joint s ref link (hd w (fun h => out (.inr h)))
    (prepared pow18 pr ctx q pre choose full) gate

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamCircuit
