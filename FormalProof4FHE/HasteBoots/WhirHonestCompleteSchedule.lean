module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteMain
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteSearch

@[expose] public section
/-! Issue the main proof requests in transcript order with four bounded searches. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteSchedule
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirStageReader (Spec Message)
open WhirLiftCache (Groups)
open WhirMainInner (Readers initial)
open WhirMainStages (opening)
open WhirMainChecks (third)
open WhirHonestCompleteColumns (Data)
open WhirHonestCompleteHead (draw nextState)
open WhirHonestCompleteChain (second state2 state3 root1 root2)
open WhirHonestCompleteEnd (omega transcript tree)
open WhirHonestCompleteMiddle (table)
open WhirHonestCompleteMain (Trace edge)
open WhirHonestCompleteSearch (program cost budget)
open WhirHonestShift (claimed)
open WhirHonestStage (Result)
open WhirForkExecution (Check next)
open WhirOodBinding (put)
open WhirMultiProof (ext)
open WhirProofRounds (request)
open WhirProofLoop (challenges)
open WhirHonestMining (cap win winner)
open WhirHonestRootProgram (computed Computes)
open WhirHonestStageRisk (seqCost scalarCost)
open WhirHonestCovered (requestCost)
open WhirSharedMachine (shared)
open NativeBabyBearLookupLogBudget (Entries)
noncomputable section

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (spec : Spec p r) (msg : Message spec) (G : Groups m r) (src : Data G)
    (a : ℕ → K)


def rootA (b : ℕ → K) := WhirHonestRootProgram.program (fun i => ext ctx 1 i)
  (table (second pr grind base) b) 15
def rootB (b : ℕ → K) := WhirHonestRootProgram.program (fun i => ext ctx 2 i)
  (table (third pr grind base) b) 13
def rootC (b : ℕ → K) := WhirHonestRootProgram.program (fun i => ext ctx 3 i)
  (WhirHonestCompletePolynomial.table (omega pr grind base) b) 12

variable (x : Result 1) (y z : Result 4)

abbrev start := nextState (edge pr grind base) 0 ctx pr spec msg G src x
abbrev row2 := claimed (claimed a x.out) y.out
abbrev row3 := claimed (row2 a x y) z.out

def first := program (edge pr grind base) 0 fuel 267 (initial (opening spec msg pr)) a
  msg.out.second.1 (rootA pr grind base ctx)
def mid (v : Input) := program (second pr grind base) 1 fuel 267
  (start pr grind base ctx spec msg G src x) (claimed a x.out) v (rootB pr grind base ctx)
def later := program (third pr grind base) 2 fuel 267
  (state2 pr grind base ctx 0 (start pr grind base ctx spec msg G src x) (claimed a x.out) y)
  (row2 a x y) y.out.reply.post (rootC pr grind base ctx)
def last := WhirHonestQuadratic.program pr 3 fuel 3
  (put (state3 pr grind base ctx 0 (start pr grind base ctx spec msg G src x)
    (claimed a x.out) y z) (row3 a x y z)) 0 z.out.reply.post

def finalInput (out : WhirHonestExecute.Result 3) := WhirMainOpenings.commit
  (WhirHonestCompletePolynomial.message (row3 a x y z) (challenges out.2) 0)
  (transcript pr z.out.reply.post out)

def mine : Check Trace :=
  next (first pr grind base ctx fuel spec msg a) fun u =>
  next (draw pr fuel spec msg u) fun v =>
  next (mid pr grind base ctx fuel spec msg G src a u v.1) fun b =>
  next (later pr grind base ctx fuel spec msg G src a u b) fun d =>
  next (last pr grind base ctx fuel spec msg G src a u b d) fun out =>
  next (request (win g 267 (finalInput pr a u b d out))) fun found =>
  .pure (some ⟨u,v,b,d,out,winner found⟩)

def price (fuel g : ℕ) :=
  cost fuel 267 g 1 (2^16-1) + ((fuel+3) +
  (cost fuel 267 g 4 (2^14-1) + (cost fuel 267 g 4 (2^13-1) +
  (3*(fuel+3) + ((2 + cap g 267) + 0)))))

variable (w : World)

theorem computedA (b : ℕ → K) : Computes w (rootA pr grind base ctx b)
    (root1 pr grind base ctx w b) (2^16-1) :=
  computed w (fun i => ext ctx 1 i) (table (second pr grind base) b) 15

theorem computedB (b : ℕ → K) : Computes w (rootB pr grind base ctx b)
    (root2 pr grind base ctx w b) (2^14-1) :=
  computed w (fun i => ext ctx 2 i) (table (third pr grind base) b) 13

theorem computedC (b : ℕ → K) : Computes w (rootC pr grind base ctx b)
    (tree pr grind base ctx w b) (2^13-1) :=
  computed w (fun i => ext ctx 3 i) (WhirHonestCompletePolynomial.table (omega pr grind base) b) 12

theorem bounded :
    Entries (mine pr grind base ctx fuel spec msg G src a) (shared w) (price fuel g) := by
  unfold mine price first mid later last
  apply seqCost _ (budget _ _ _ _ _ _ _ _ _ _ (fun b => (computedA pr grind base ctx w b).2.le))
  intro
  apply seqCost _ (scalarCost _ _ _ _ _)
  intro
  apply seqCost _ (budget _ _ _ _ _ _ _ _ _ _ (fun b => (computedB pr grind base ctx w b).2.le))
  intro
  apply seqCost _ (budget _ _ _ _ _ _ _ _ _ _ (fun b => (computedC pr grind base ctx w b).2.le))
  intro
  apply seqCost _ (WhirHonestQuadratic.budget _ _ _ _ _ _ _ _)
  intro
  exact seqCost _ (requestCost _ (WhirHonestMining.cost _ _ _ _)) fun _ => Entries.pure _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteSchedule
