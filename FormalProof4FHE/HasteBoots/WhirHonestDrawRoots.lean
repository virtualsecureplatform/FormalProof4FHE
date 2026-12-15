module
public import FormalProof4FHE.HasteBoots.WhirHonestFourRoots

@[expose] public section
/-! Retain both the raw tree descriptor and the committed digest in
one traversal. The first commitment selects inputs for the other rows. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDrawRoots
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirHonestRootSelector.Row (merkle finish cost exact_cost)
open WhirHonestLayout (Layout info tree)
open WhirHonestRound (commitments)
open WhirGroupSlots (Row Blocks Info)
open WhirMultiProof (Descriptor)
open WhirHonestFourRoots (Roots budget total)
noncomputable section

abbrev Pair := Descriptor × Digest

variable (l : Layout) (ctx : Digest)

def one (rows : Blocks) (i : Row) : Program Pair :=
  OracleProgram.bind (merkle l ctx rows i) fun t =>
  OracleProgram.bind (finish l ctx i t) fun d =>
    .pure (⟨t,l.slot i,l.width i⟩,d)

def pair (w : World) (d : Info) (i : Row) : Pair :=
  (d i,(commitments w ctx d).roots i)

private theorem retain (w : World) (p : Program Digest) (f : Digest → Program Digest)
    (g : Digest → Descriptor) (x y : Digest) (n : ℕ)
    (hx : (run p (shared w)).run.1 = x)
    (hy : WhirHonestRootProgram.Computes w (OracleProgram.bind p f) y n) :
    let prog := OracleProgram.bind p fun t => OracleProgram.bind (f t) fun d => .pure (g t,d)
    (run prog (shared w)).run.1 = (g x,y) ∧ (run prog (shared w)).run.2.length = n := by
  intro prog
  unfold prog
  unfold WhirHonestRootProgram.Computes at hy
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,hx] at hy ⊢
  refine ⟨Prod.ext rfl hy.1,?_⟩
  change ((run p (shared w)).run.2 ++ ((run (f x) (shared w)).run.2 ++ [])).length = n
  rw [List.append_nil]
  exact hy.2

theorem row (w : World) (rows : Blocks) (i : Row) :
    (run (one l ctx rows i) (shared w)).run.1 = pair ctx w (info l w ctx rows) i ∧
    (run (one l ctx rows i) (shared w)).run.2.length = cost l i := by
  have h := exact_cost l ctx rows i w
  have t : (run (merkle l ctx rows i) (shared w)).run.1 = tree l w ctx rows i :=
    (WhirHonestRootProgram.computed w (fun j => WhirMultiProof.plain ctx j)
      (fun j (v : Fin (l.width i).val) => rows (l.order i v.val) j) 15).1
  exact retain w (merkle l ctx rows i) (finish l ctx i)
    (fun r => ⟨r,l.slot i,l.width i⟩) _ _ _ t h

def collect (first : Program Pair) (later : Digest → Row → Program Pair) :=
  OracleProgram.bind first fun a =>
  OracleProgram.bind (later a.2 1) fun b =>
  OracleProgram.bind (later a.2 2) fun c =>
  OracleProgram.bind (later a.2 3) fun d =>
  .pure (![a,b,c,d] : Row → Pair)

theorem collected (first : Program Pair) (later : Digest → Row → Program Pair)
    (w : World) (v : Row → Pair)
    (start : (run first (shared w)).run.1 = v 0 ∧ (run first (shared w)).run.2.length = cost l 0)
    (rest : ∀ i, (run (later (v 0).2 i) (shared w)).run.1 = v i ∧
      (run (later (v 0).2 i) (shared w)).run.2.length = cost l i) :
    (run (collect first later) (shared w)).run.1 = v ∧
    (run (collect first later) (shared w)).run.2.length = budget l := by
  unfold collect budget total
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,start.1,start.2,
    (rest _).1,(rest _).2,List.length_append]
  constructor
  · funext i
    fin_cases i <;> rfl
  · rfl

open WhirOodBinding (Auxiliary)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirHonestParent (Early before describe descriptors first digest)
open WhirHonestSource (blocks)
open WhirHonestTemplate (sources)
variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (c : Case) (a b d : Memory)

def schedule :=
  collect (one l c.ctx (blocks aux.first.w (before a b d) aux.first.half) 0)
    (fun r => one l c.ctx (blocks aux.first.w (sources c r a b d) aux.first.half))

theorem scheduled (w : World) (early : Early l) :
    (run (schedule l aux c a b d) (shared w)).run.1 =
      pair c.ctx w (descriptors aux l w c a b d) ∧
    (run (schedule l aux c a b d) (shared w)).run.2.length = budget l := by
  have eq : pair c.ctx w (descriptors aux l w c a b d) 0 =
      pair c.ctx w (describe aux l w c (before a b d)) 0 := by
    dsimp only [pair,commitments]
    rw [first aux l w c a b d early]
  apply collected
  · rw [eq]
    exact row _ _ _ _ _
  · intro i
    rw [eq]
    exact row _ _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestDrawRoots
