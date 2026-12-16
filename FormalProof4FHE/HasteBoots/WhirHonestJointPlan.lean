module
public import FormalProof4FHE.HasteBoots.WhirHonestLogRecovery

@[expose] public section
/-! Preparation and the selected verifier contribute to one command history.
The reference plan reproduces that history on the realized branch. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointPlan
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open WhirSharedMachine (shared history)
open WhirGroundQueries (answer)
open WhirForkPath (Public)
open WhirForkExecution (Check)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
open WhirRepresentative (Geometry step)
open WhirCausalTrace (selectors)
open WhirHonestAdaptiveRounds (Plan start residual)
open WhirHonestLogRecovery (loss)
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type}

structure Setup (n m k g : ℕ) where
  pub : Public n m k
  z : Geometry g
  fuel : ℕ
  init : Check (Parent × Wire k)

variable (pre : Program X) (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ)

def selected (x : X) : Plan n m k g :=
  let s := choose x
  ⟨pr,{s.pub with ctx := ctx},s.z,q,s.fuel,s.init⟩

def program := OracleProgram.bind pre fun x => start (selected choose pr ctx q x)

def joined (x : X) : Plan n m k g :=
  {selected choose pr ctx q x with init := OracleProgram.bind pre fun y => (choose y).init}

theorem execution (u : World) :
    (run (start (joined pre choose pr ctx q (answer pre u))) (shared u)).run =
      (run (program pre choose pr ctx q) (shared u)).run := by
  simp only [program,WhirHonestAdaptiveRounds.start,joined,selected,WhirCausalTrace.prog,WhirRepresentative.program,
    WhirForkVerifier.pipeline,WhirForkExecution.next,OracleProgram.run_bind,
    ObservationReplay.run_bind,answer,List.append_assoc]

theorem accepted (u : World) (a : Parent) (p : Wire k) (o : Output k) :
    let v := joined pre choose pr ctx q (answer pre u)
    WhirRepresentative.Accepted v.z pr v.pub q v.fuel v.init u a p o ↔
      (history (step k) q (program pre choose pr ctx q) u).1 = .inr (some (a,p,o)) := by
  change (history (step k) q (start (joined pre choose pr ctx q (answer pre u))) u).1 = .inr (some (a,p,o)) ↔ _
  rw [WhirPrefixCongruence.done,WhirPrefixCongruence.done,execution pre choose pr ctx q u]

theorem cache (u : World) :
    WhirMerkleCache.cache (step k) (start (joined pre choose pr ctx q (answer pre u))) q u =
      WhirMerkleCache.cache (step k) (program pre choose pr ctx q) q u :=
  WhirPrefixCongruence.cache_same q (congrArg Prod.snd (execution pre choose pr ctx q u))

omit [NeZero k] in
theorem same_selectors (a b : Public n m k) :
    selectors pr a = selectors pr b := rfl

private theorem rewrite_loss (v : Plan n m k g) :
    residual v = loss v.q (start v) v.pr v.pub.ctx (selectors v.pr v.pub) := rfl

theorem reconstruction (hq : q ≤ 2^46) :
    law {u | u ∈ residual (joined pre choose pr ctx q (answer pre u))} ≤
      1 / 2^369 + 1 / 2^163 := by
  let d := (choose (answer pre (fun _ => 0))).pub
  have eq : {u | u ∈ residual (joined pre choose pr ctx q (answer pre u))} =
      loss q (program pre choose pr ctx q) pr ctx (selectors pr d) := by
    ext u
    rw [Set.mem_ofPred_eq,rewrite_loss]
    let v := joined pre choose pr ctx q (answer pre u)
    rw [same_selectors v.pr v.pub d]
    exact WhirHonestLogRecovery.same q (congrArg Prod.snd (execution pre choose pr ctx q u))
      pr ctx (selectors pr d)
  rw [eq]
  exact WhirHonestLogRecovery.bound q _ _ _ _ hq

end
end FormalProof4FHE.HasteBoots.WhirHonestJointPlan
