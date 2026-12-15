module
public import FormalProof4FHE.HasteBoots.WhirHonestDrawRoots
public import FormalProof4FHE.HasteBoots.WhirHonestDrawRisk

@[expose] public section
/-! Generate the verifier's scalar inputs for a fixed case and
memories. Only the layout restriction on the first group is needed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDrawHeader
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open OracleProgram (Program run)
open WhirHonestDrawSelector (Task)
open WhirHonestDrawRoots (Pair schedule scheduled)
open WhirHonestDrawRisk (limit good)
open WhirHonestDrawSearch (risk)
open WhirHonestFourRoots (budget)
open WhirHonestHeader (Header finish)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Early seed)
open WhirOodBinding (Auxiliary)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirGoldFour (K)
open WhirGroupSlots (Row)
open WhirHonestDraws (Samples)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (c : Case) (h : Header) (a b d : Memory) (v : ℕ → K)

def build (rs : Row → Pair) : Task c.n c.m c.k :=
  let msg : WhirProofRounds.Message := ⟨0,0,0⟩
  let p := h.start
  let par := {p with fields := (p.fields.1,p.fields.2.1,p.fields.2.2.1,
    (rs 0).2,(rs 1).2,(rs 2).2,(rs 3).2)}
  ⟨c.ctx,WhirHonestCompiled.spec c,par,a,b,d,
    ⟨0,⟨0,0,0⟩,0,fun i => (rs i).1,fun _ _ => false,0,0,
      ⟨⟨0,msg⟩,⟨0,msg⟩,⟨0,msg⟩,0,⟨fun _ => [],[],[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨0,0,⟨[],[]⟩⟩⟩⟩,
    aux.first.w,v⟩

def choose := OracleProgram.bind (schedule l aux c a b d) fun rs =>
  .pure (build aux c h a b d v rs)

def task (w : World) : Task c.n c.m c.k :=
  ⟨c.ctx,WhirHonestCompiled.spec c,finish aux l w c h a b d,a,b,d,
    seed aux l w c a b d,aux.first.w,v⟩

private theorem mapped {A B : Type} (p : Program A) (f : A → B) (x : A) (cost : ℕ) (w : World)
    (ok : (run p (shared w)).run.1 = x ∧ (run p (shared w)).run.2.length = cost) :
    let g := OracleProgram.bind p fun a => .pure (f a)
    (run g (shared w)).run.1 = f x ∧ (run g (shared w)).run.2.length = cost := by
  intro g
  unfold g
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,ok.1,List.length_append,ok.2]
  exact ⟨rfl,rfl⟩

theorem selected (w : World) (early : Early l) :
    (run (choose aux l c h a b d v) (shared w)).run.1 = task aux l c h a b d v w ∧
    (run (choose aux l c h a b d v) (shared w)).run.2.length = budget l := by
  exact mapped (schedule l aux c a b d) (build aux c h a b d v) _ _ w
    (scheduled l aux c a b d w early)

theorem bound (early : Early l) (pos : 0 < c.fuel) :
    let _ := c.nz
    law {w | ¬ Samples c.d c.ctx (WhirHonestCompiled.spec c) (finish aux l w c h a b d)
      a b d (seed aux l w c a b d) c.fuel w aux.first.w v} ≤
      risk c.fuel (limit c.fuel (budget l) c.k) := by
  let _ := c.nz
  refine (measure_mono ?_).trans (WhirHonestDrawRisk.bound c.d c.fuel
    (choose aux l c h a b d v) (budget l) pos)
  intro w bad
  have eq := selected aux l c h a b d v w early
  refine ⟨eq.2.le,?_⟩
  rw [eq.1]
  exact bad

open WhirHonestProver (throughEta start)
open WhirGroundQueries (answer)
open WhirHonestChain (Nonces)
open WhirHonestHeader (draws)
open WhirHonestFailure (Rejected)

def Remaining (w : World) (ns : Nonces) :=
  let p := finish aux l w c h a b d
  let s := seed aux l w c a b d
  ∀ fo, answer (throughEta aux w c p a b d s v) w = some fo →
    ¬ Rejected aux w (start c p a b d v fo.1 fo.2) ns

theorem all_nonces (early : Early l) (pos : 0 < c.fuel) :
    law {w | ∃ ns, Remaining aux l c h a b d v w ns ∧
      ¬ draws aux l w c h a b d v ns} ≤ risk c.fuel (limit c.fuel (budget l) c.k) := by
  refine (measure_mono ?_).trans (bound aux l c h a b d v early pos)
  rintro w ⟨ns,rest,bad⟩ samples
  exact bad ⟨samples,rest⟩

open WhirHonestHeader (complete exact_run)
open WhirHonestParent (Clean)
open WhirHonestStatement (Lookups)
open WhirPbsRelation (circuit)

theorem completion (early : Early l) (pos : 0 < c.fuel) :
    law {w | let p := finish aux l w c h a b d
      WhirRadixRows.Valid (circuit c p) a (WhirPbsWord.memory (circuit c p) a) ∧
      Lookups c p a b d ∧ Clean aux l w c a b d ∧
      ∃ ns, Remaining aux l c h a b d v w ns ∧ ¬ complete aux l w c h a b d v ns} ≤
      risk c.fuel (limit c.fuel (budget l) c.k) := by
  refine (measure_mono ?_).trans (all_nonces aux l c h a b d v early pos)
  rintro w ⟨valid,lookup,clean,ns,rest,bad⟩
  exact ⟨ns,rest,fun draw => bad ((exact_run aux l w c h a b d v ns early valid lookup).mpr
    ⟨draw,clean⟩)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestDrawHeader
