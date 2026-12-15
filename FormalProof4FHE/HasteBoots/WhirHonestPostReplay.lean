module
public import FormalProof4FHE.HasteBoots.WhirHonestPostChain

@[expose] public section
/-! Each nonce chosen on the shared tape replays its own stage.
The resulting tuple passes the existing post-eta rejection test. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPostReplay
open InputIndexedOracle NativeTranscript
open WhirOodBinding (Auxiliary put Edge)
open WhirHonestChain (Setup Nonces first second third last Valid build)
open WhirHonestPostChain (program one two three computedRoot computedFinal transcript)
open WhirHonestMining (Good cap)
open WhirHonestCovered (Returns Enough read done)
open WhirHonestStage (Result)
open WhirHonestFailure (Rejected rejected)
open WhirJointQueries (Nonce)
noncomputable section

section
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedSumcheck (State)
open WhirHonestStage (generate)
open OracleProgram (Program)
variable {S R : Type} {q b k d t g : ℕ} (edge : Edge S R q b k d t g)
    (round fuel batches : ℕ) (s : State K) (a : ℕ → K) (pre : Input)
    (root : (ℕ → K) → Program Digest)

variable (w : World)
private theorem checked (log : List Observation) (pos : 0 < fuel)
    (ok : Enough w log edge.profile fuel) (mine : Good g batches w)
    (digest : (ℕ → K) → Digest) {cost : ℕ} (eq : ∀ src, WhirHonestRootProgram.Computes w (root src) (digest src) cost) :
    Returns w log (WhirHonestPostStage.program edge round fuel batches s a pre root) (fun r =>
      r.stage.msg.nonce.val < cap g batches ∧
      generate edge w round fuel s a pre digest r.stage.msg.nonce = some r) :=
  WhirHonestPostStage.generated edge round fuel batches s a pre root w log pos ok mine digest
    (fun src => (eq src).1)
end

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (c : Setup) (batches : ℕ)
    (w : World)

def Small (g batches : ℕ) (ns : Nonces) :=
  ns.one.val < cap g batches ∧ ns.two.val < cap g batches ∧
  ns.three.val < cap g batches ∧ ns.final.val < cap g batches

structure Clear (log : List Observation) : Prop where
  first : Enough w log aux.first.profile c.fuel
  second : Enough w log aux.second.profile c.fuel
  third : Enough w log aux.third.profile c.fuel
  last : Enough w log aux.last.profile c.fuel

theorem passes (x : Result 2) (y z : Result 3) (r : WhirHonestExecute.Result 1)
    (n : Nonce) (h1 : first aux w c x.stage.msg.nonce = some x)
    (h2 : second aux w c x y.stage.msg.nonce = some y)
    (h3 : third aux w c x y z.stage.msg.nonce = some z)
    (h4 : last aux w c x y z = some r) (h5 : Valid aux w c x y z r n) :
    ¬ Rejected aux w c ⟨x.stage.msg.nonce,y.stage.msg.nonce,z.stage.msg.nonce,n⟩ := by
  rw [← rejected]
  simp only [build,h1,h2,h3,h4,Option.bind_some,h5,ite_true]
  exact Option.some_ne_none _

open WhirHonestChain (state1 state2 state3 path1 path2 path3)

theorem first_state (x : Result 2) : state1 aux 0 c x = state1 aux w c x := by
  have resp : WhirProofLoop.startResponse q aux c.eta (path1 aux 0 c x) x.out =
      WhirProofLoop.startResponse q aux c.eta (path1 aux w c x) x.out := by
    unfold WhirProofLoop.startResponse WhirProofProgram.Base.blocks WhirProofProgram.Base.mask
    rfl
  unfold state1
  rw [resp]

theorem second_state (x : Result 2) (y : Result 3) :
    state2 aux 0 c x y = state2 aux w c x y := by
  have resp : WhirProofLoop.responseAt q aux.second y.out (path2 aux 0 c x y) =
      WhirProofLoop.responseAt q aux.second y.out (path2 aux w c x y) := by
    unfold WhirProofLoop.responseAt WhirProofRounds.values
    rfl
  unfold state2
  rw [first_state aux c w x,resp]

theorem third_state (x : Result 2) (y z : Result 3) :
    state3 aux 0 c x y z = state3 aux w c x y z := by
  have resp : WhirProofLoop.responseAt q aux.third z.out (path3 aux 0 c x y z) =
      WhirProofLoop.responseAt q aux.third z.out (path3 aux w c x y z) := by
    unfold WhirProofLoop.responseAt WhirProofRounds.values
    rfl
  unfold state3
  rw [second_state aux c w x y,resp]

variable (log : List Observation) (pos : 0 < c.fuel) (ok : Clear aux c w log)
    (mine : Good g batches w)
include pos ok mine

private theorem step1 : Returns w log (one aux c batches) (fun x =>
    x.stage.msg.nonce.val < cap g batches ∧ first aux w c x.stage.msg.nonce = some x) :=
  checked _ _ _ _ _ _ _ _ _ _ pos ok.first mine _
    (fun a => (computedRoot c w aux.second 1 a))

private theorem step2 (x : Result 2) : Returns w log (two aux c batches x) (fun y =>
    y.stage.msg.nonce.val < cap g batches ∧ second aux w c x y.stage.msg.nonce = some y) := by
  unfold two
  rw [first_state aux c w x]
  exact checked _ _ _ _ _ _ _ _ _ _ pos ok.second mine _
    (fun a => (computedRoot c w aux.third 2 a))

private theorem step3 (x : Result 2) (y : Result 3) : Returns w log (three aux c batches x y)
    (fun z => z.stage.msg.nonce.val < cap g batches ∧ third aux w c x y z.stage.msg.nonce = some z) := by
  unfold three
  rw [second_state aux c w x y]
  exact checked _ _ _ _ _ _ _ _ _ _ pos ok.third mine _
    (fun a => (computedFinal aux c w a))

omit mine in
private theorem step4 (x : Result 2) (y z : Result 3) :
    Returns w log (WhirHonestPostChain.last aux c x y z)
      (fun r => last aux w c x y z = some r) := by
  unfold WhirHonestPostChain.last
  rw [third_state aux c w x y z]
  exact WhirHonestQuadratic.generated _ _ _ _ _ _ _ _ _ pos ok.last

omit pos ok in
private theorem mined (x : Result 2) (y z : Result 3) (r : WhirHonestExecute.Result 1) :
    Returns w log (WhirProofRounds.request
      (WhirHonestMining.win g batches (transcript aux c x y z r)))
      (fun found => let n := WhirHonestMining.winner found
                    n.val < cap g batches ∧ Valid aux w c x y z r n) := by
  intro sub
  obtain ⟨found,hit,eq⟩ := read w log _ sub
  refine ⟨found,hit,?_⟩
  rw [← eq]
  exact WhirHonestMining.valid g batches (transcript aux c x y z r) w mine

theorem generated :
    Returns w log (program aux c batches) (fun ns => Small g batches ns ∧ ¬ Rejected aux w c ns) := by
  unfold program
  apply WhirHonestCovered.seq w log (step1 aux c batches w log pos ok mine)
  intro x hx
  apply WhirHonestCovered.seq w log (step2 aux c batches w log pos ok mine x)
  intro y hy
  apply WhirHonestCovered.seq w log (step3 aux c batches w log pos ok mine x y)
  intro z hz
  apply WhirHonestCovered.seq w log (step4 aux c w log pos ok x y z)
  intro r hr
  apply WhirHonestCovered.seq w log (mined aux c batches w log mine x y z r)
  intro found valid
  apply done
  exact ⟨⟨hx.1,hy.1,hz.1,valid.1⟩,passes aux c w x y z r _ hx.2 hy.2 hz.2 hr valid.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPostReplay
