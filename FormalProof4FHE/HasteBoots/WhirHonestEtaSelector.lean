module
public import FormalProof4FHE.HasteBoots.WhirHonestEtaProgram

@[expose] public section
/-! Select the actual continuation from fixed public inputs. Its
history includes both the descriptor schedule and mask tree. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEtaSelector
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirGoldFour (K)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestParent (Early seed)
open WhirHonestHeader (Header finish)
open WhirHonestProver (throughEta start)
open WhirHonestDrawHeader (choose selected task)
open WhirHonestDrawSelector (Task root)
open WhirHonestEtaProgram (generate bounded cost)
open WhirHonestChain (Setup)
open WhirHonestCovered (requestCost)
open WhirHonestStageRisk (seqCost)
open WhirProofRounds (request)
open WhirForkExecution (Check next)
open WhirGroundQueries (answer)
open WhirSharedMachine (shared)
open WhirHonestRootProgram (computed)
open NativeBabyBearLookupLogBudget (Entries)
open WhirMultiProof (plain)
open WhirOpeningRows (lanes)
open WhirHonestSource (mask)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (c : Case) (h : Header) (a b d : Memory) (v : ℕ → K)

def resume (t : Task c.n c.m c.k) : Check Setup :=
  let _ := c.nz
  next (request (root t)) fun digest =>
  next (generate c.d t.ctx t.spec t.p t.a t.b t.d t.seed c.fuel t.v digest) fun fo =>
    .pure (some (start c t.p t.a t.b t.d t.v fo.1 fo.2))

def program := next (request (choose aux l c h a b d v)) (resume c)

def limit := WhirHonestFourRoots.budget l + ((2^16-1) + (cost c.fuel c.k + 0))

variable (w : World)

theorem tree (t : Task c.n c.m c.k) :
    WhirHonestRootProgram.Computes w (root t)
      (WhirHonestBase.maskRoot w t.ctx (mask t.omega t.v)) (2^16-1) :=
  computed w (fun i => plain t.ctx i) (lanes (mask t.omega t.v)) 15

theorem budget (early : Early l) :
    Entries (program aux l c h a b d v) (shared w) (limit l c) := by
  unfold program limit
  apply seqCost _ (requestCost _ (selected aux l c h a b d v w early).2.le)
  intro t
  unfold resume
  apply seqCost _ (requestCost _ (tree c w t).2.le)
  intro digest
  let _ := c.nz
  exact seqCost _ (bounded _ _ _ _ _ _ _ _ _ _ _ _) fun _ => Entries.pure _ _ _

theorem hit (early : Early l) :
    let p := finish aux l w c h a b d
    let s := seed aux l w c a b d
    ∀ fo, answer (throughEta aux w c p a b d s v) w = some fo →
      answer (program aux l c h a b d v) w = some (start c p a b d v fo.1 fo.2) := by
  intro p s fo ok
  let t := task aux l c h a b d v w
  rw [program,WhirHonestDraw.bind,WhirHonestDraw.read,(selected aux l c h a b d v w early).1,
    Option.bind_some,resume,WhirHonestDraw.bind,WhirHonestDraw.read,(tree c w t).1,
    Option.bind_some,WhirHonestDraw.bind]
  change (answer (throughEta aux w c p a b d s v) w).bind _ = _
  rw [ok]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestEtaSelector
