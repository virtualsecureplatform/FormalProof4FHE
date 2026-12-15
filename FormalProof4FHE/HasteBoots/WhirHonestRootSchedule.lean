module
public import FormalProof4FHE.HasteBoots.WhirHonestFourRoots

@[expose] public section
/-! The initial auxiliary root fixes the recipe and the two multiplicity
memories. The same digest supplies the gate template for the last root. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRootSchedule
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirHonestRecipeSelection (FirstOnly independent early)
open WhirHonestSource (blocks)
open WhirHonestParent (before digest descriptors first input)
open WhirHonestPathHeader (roots)
open WhirHonestTemplate (sources)
open WhirHonestFourRoots (Roots budget computed)
open WhirSharedMachine (shared)
open OracleProgram (run)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (c : Case) (a : Memory) (b d : Digest → Memory)

def initial := blocks aux.first.w (before a 0 0) aux.first.half

def later (r : Digest) :=
  blocks aux.first.w (sources c r a (b r) (d r)) aux.first.half

def pick := WhirHonestFourRoots.program l c.ctx (initial aux a) (later aux c a b d)

def chosen (w : World) :=
  let r := digest aux l w c a 0 0
  roots aux l w c a (b r) (d r)

theorem root (w : World) (ok : FirstOnly l) :
    chosen aux l c a b d w 0 = digest aux l w c a 0 0 := by
  let r := digest aux l w c a 0 0
  refine Eq.trans ?_ (independent aux l c a (b r) (d r) ok (w := w))
  change roots aux l w c a (b r) (d r) 0 = _
  simp only [roots,digest,WhirHonestRound.commitments,
    first aux l w c a (b r) (d r) (early ok)]

theorem exact_run (w : World) (ok : FirstOnly l) :
    (run (pick aux l c a b d) (shared w)).run.1 = chosen aux l c a b d w ∧
    (run (pick aux l c a b d) (shared w)).run.2.length = budget l := by
  apply computed l c.ctx (initial aux a) (later aux c a b d)
  · exact root aux l c a b d w ok
  · rw [root aux l c a b d w ok]
    let r := digest aux l w c a 0 0
    change roots aux l w c a (b r) (d r) = _
    unfold roots descriptors input
    rw [independent aux l c a (b r) (d r) ok]
    rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestRootSchedule
