module
public import FormalProof4FHE.HasteBoots.WhirHonestTemplate
public import FormalProof4FHE.HasteBoots.WhirHonestGroups

@[expose] public section
/-! Commit the auxiliary row before selecting the gate template.
The gate row may be grouped with other rows outside the first group. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParent
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirOtp (Memory)
open WhirHonestSource (Rows blocks)
open WhirHonestLayout (Layout info tree hash Distinct)
open WhirHonestTemplate (sources)
open WhirHonestGroups (attach)
open WhirHonestRound (commitments)
open WhirOodBinding (Auxiliary)
open WhirRootRegistration (root)
noncomputable section

def Early (l : Layout) := ∀ j < (l.width 0).val, l.order 0 j ≠ 3

theorem early : Early WhirHonestLayout.standalone := fun _ _ => by change (0 : Fin 4) ≠ 3; decide

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout) (w : World)
    (c : Case) (p : Parent) (a b d : Memory)

def before : Rows := ![a,b,d,0]

def describe (r : Rows) := info l w c.ctx (blocks aux.first.w r aux.first.half)

def digest := (commitments w c.ctx (describe aux l w c (before a b d))).roots 0

def input := sources c (digest aux l w c a b d) a b d
def descriptors := describe aux l w c (input aux l w c a b d)
def parent := attach w c.ctx p (descriptors aux l w c a b d)

theorem block_eq (r s : Rows) (i : WhirGroupSlots.Row) (eq : r i = s i) :
    blocks aux.first.w r aux.first.half i = blocks aux.first.w s aux.first.half i := by
  let f := fun m : Memory => blocks aux.first.w (fun _ => m) aux.first.half i
  exact congrArg f eq

theorem first (h : Early l) :
    descriptors aux l w c a b d 0 = describe aux l w c (before a b d) 0 := by
  let r := input aux l w c a b d
  let s := before a b d
  have eq : (fun i (j : Fin (l.width 0).val) =>
      blocks aux.first.w r aux.first.half (l.order 0 j.val) i) =
      (fun i (j : Fin (l.width 0).val) =>
      blocks aux.first.w s aux.first.half (l.order 0 j.val) i) := by
    funext i j
    have same (u : Fin 4) (hu : u ≠ 3) : r u = s u := by
      fin_cases u <;> first | rfl | exact (hu rfl).elim
    exact congrFun (block_eq aux r s _ (same _ (h _ j.isLt))) i
  have trees : tree l w c.ctx (blocks aux.first.w r aux.first.half) 0 =
      tree l w c.ctx (blocks aux.first.w s aux.first.half) 0 := by
    unfold tree WhirHonestLayout.hash
    rw [eq]
  exact congrArg (fun t => WhirMultiProof.Descriptor.mk t (l.slot 0) (l.width 0)) trees

theorem selected (h : Early l) :
    root (parent aux l w c p a b d) = digest aux l w c a b d := by
  change (commitments w c.ctx (descriptors aux l w c a b d)).roots 0 = _
  simp only [digest,commitments,first aux l w c a b d h]

theorem actual (h : Early l) :
    WhirHonestProver.rows c (parent aux l w c p a b d) a b d = input aux l w c a b d := by
  rw [WhirHonestTemplate.same,selected aux l w c p a b d h]
  rfl

def seed : WhirForkVerifier.Wire c.k :=
  let msg : WhirProofRounds.Message := ⟨0,0,0⟩
  ⟨0,⟨0,0,0⟩,0,descriptors aux l w c a b d,fun _ _ => false,0,0,
    ⟨⟨0,msg⟩,⟨0,msg⟩,⟨0,msg⟩,0,⟨fun _ => [],[],[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨0,0,⟨[],[]⟩⟩⟩⟩

def Clean := Distinct l w c.ctx (blocks aux.first.w (input aux l w c a b d) aux.first.half)

theorem separate : Clean aux WhirHonestLayout.standalone w c a b d :=
  WhirHonestLayout.singles _ _ _

theorem ready (good : Clean aux l w c a b d) :
    let dd := descriptors aux l w c a b d
    WhirGroupSlots.Accepted dd (WhirHonestGroups.derived dd) ∧
    WhirHonestPrepare.Roots w dd
      (WhirForkCache.commits c.ctx (parent aux l w c p a b d)) := by
  exact ⟨(WhirHonestGroups.prepared l w c.ctx _ p good).1,WhirHonestGroups.roots w c.ctx p _⟩

theorem committed (h : Early l) (good : Clean aux l w c a b d) :
    WhirHonestProver.Committed aux w c (parent aux l w c p a b d) a b d
      (seed aux l w c a b d) := by
  unfold WhirHonestProver.Committed
  rw [actual aux l w c p a b d h]
  exact (WhirHonestGroups.prepared l w c.ctx _ p good).2.1

end
end FormalProof4FHE.HasteBoots.WhirHonestParent
