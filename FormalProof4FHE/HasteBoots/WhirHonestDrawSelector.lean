module
public import FormalProof4FHE.HasteBoots.WhirHonestDrawProgram
public import FormalProof4FHE.HasteBoots.WhirHonestRootProgram

@[expose] public section
/-! Compute the actual child input and the depth-15 mask commitment
for the scalar draw program. Both are charged on the shared oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDrawSelector
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open OracleProgram (Program run)
open WhirHonestDrawProgram (Job actual)
open WhirGoldFour (K)
open WhirForkVerifier (Wire)
open WhirAuxFork (Parent fork)
open WhirOtp (Memory)
open WhirMultiplicity (Lookup)
open WhirHonestSource (mask)
open WhirMultiProof (plain)
open WhirOpeningRows (lanes)
open WhirHonestRootProgram (program computed)
noncomputable section

structure Task (n m k : ℕ) where
  ctx : Digest
  spec : Parent → Lookup n m k
  p : Parent
  a : Memory
  b : Memory
  d : Memory
  seed : Wire k
  omega : K
  v : ℕ → K

variable {n m k : ℕ} (pr : Digest) (t : Task n m k)

def root := program (fun i => plain t.ctx i) (lanes (mask t.omega t.v)) 15

def pick : Program (Job n m k) :=
  OracleProgram.bind (fork pr t.p) fun child =>
  OracleProgram.bind (root t) fun digest =>
    .pure ⟨t.ctx,t.spec,t.p,t.a,t.b,t.d,t.seed,t.v,
      (child.2.bytes.map Transcript.input).getD [],digest⟩

def cost : ℕ := 7 + (2^16 - 1)

private theorem paired {A B C : Type} (p : Program A) (q : Program B) (f : A → B → C)
    (w : World) (x : A) (y : B) (i j : ℕ)
    (hp : (run p (shared w)).run.1 = x) (hq : (run q (shared w)).run.1 = y)
    (hi : (run p (shared w)).run.2.length = i) (hj : (run q (shared w)).run.2.length = j) :
    let prog := OracleProgram.bind p fun a => OracleProgram.bind q fun b => .pure (f a b)
    (run prog (shared w)).run.1 = f x y ∧ (run prog (shared w)).run.2.length = i+j := by
  intro prog
  unfold prog
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,List.length_append,hp,hq,hi,hj]
  exact ⟨rfl,by change i + (j + 0) = _; omega⟩

theorem selected (w : World) :
    (run (pick pr t) (shared w)).run.1 =
      actual pr w t.ctx t.spec t.p t.a t.b t.d t.seed t.omega t.v ∧
    (run (pick pr t) (shared w)).run.2.length = cost := by
  have len : (run (fork pr t.p) (shared w)).run.2.length = 7 := by
    rw [fork,TypedTranscriptChild.run_forkCore]
    rfl
  have tree := computed w (fun i => plain t.ctx i) (lanes (mask t.omega t.v)) 15
  let f := fun (c : Transcript × TypedTranscriptChild.Child) (d : Digest) =>
    (⟨t.ctx,t.spec,t.p,t.a,t.b,t.d,t.seed,t.v,
      (c.2.bytes.map Transcript.input).getD [],d⟩ : Job n m k)
  have h := paired (fork pr t.p) (root t) f w _ _ _ _ rfl tree.1 len tree.2
  refine ⟨h.1.trans ?_,h.2⟩
  unfold f
  rw [WhirAuxFork.actual]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestDrawSelector
