module
public import FormalProof4FHE.HasteBoots.HayateCollect
public import FormalProof4FHE.HasteBoots.HayateHadamard

@[expose] public section
/-!
# Six atomic packed checks, followed by authentication

The matrix query in each certificate is the query reconstructed by
that check. The same source tuple must open the six sets of unfolded
factor claims and belong to the list fixed at the shared-key draw.
-/
namespace FormalProof4FHE.HasteBoots.HayateProducts

open HayateAtomic (V)
open HayatePacked (nodes)
open HayateMatrix (Source Certificate)
open HayateBundles (Tuple)
open HayateCubic (Pool)
open HayateHadamard (Data Input shape mix commute)
open HayateShared (Family)
open HayateCoins (Vector)
open HayateScript HayateChecks HayateStage
open HayateSparse (Trace)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {r d g t n : ℕ} {log : Log} {bs : List Bool}

structure Proof (r d n t g : ℕ) where
  data : Data r d n t g
  proofs : Fin 6 → HayateZero.Proof (shape t) n
  values : Fin 6 → Input t g → V

structure Result (n : ℕ) where
  tau : Vector 6
  rounds : Fin 6 → HayateZero.Result n

def calls (n : ℕ) := [true] ++ HayateCollect.calls (List.replicate (n+2) false) 6

theorem count (n : ℕ) :
    (calls n).length = 1 + 6*(n+2) ∧ (calls n).count true = 1 := by
  have h := HayateCollect.counts (List.replicate (n+2) false) 6
  simp [calls,h.1,h.2,List.count_replicate,Nat.add_comm]

namespace Proof

variable (p : Pool (Tuple r)) (a : Proof r d n t g)

def play : Script (Result n) (calls n) :=
  (Family.play p a.data.family).bind fun tau =>
  (HayateCollect.sequence 6 (fun c =>
    (a.proofs c).play p (fun u => a.data.layer u (tau c)))).map fun rounds =>
    ⟨tau,rounds⟩

def check (res : Result n) :=
  ∀ c, (res.rounds c).2 ∧ (res.rounds c).1.check (shape t).arity (shape t).coefficient
    (shape t).indices (mix (a.values c) (res.tau c)) = true

def linked (res : Result n) (stage : Stage d r bs) :=
  ∀ c j, Nonempty (Certificate (a.data.tables j) stage.batch.req
    ((res.rounds c).1.query nodes) (a.values c j))

theorem recover {res : Result n} (safe : Safe log) (run : Runs log (play p a) res)
    (pass : a.check res) {u : Tuple r} (mem : u ∈ p.list)
    (authenticated : ∀ c j, a.values c j = ((res.rounds c).1.query nodes).fold (a.data.original u j)) :
    a.data.valid u := by
  obtain ⟨tau,ht,more⟩ := run.bind
  obtain ⟨z,hz,rfl⟩ := more.map
  apply a.data.recover u p safe ht mem
  intro c
  have verified := HayateCollect.individual hz c
  refine (a.proofs c).checked_sources p (fun u => a.data.layer u (tau c)) safe
    verified (pass c).1 mem _ (pass c).2 ?_
  intro j
  rw [funext (authenticated c)]
  exact commute _ _ _ _

theorem of_stage {res : Result n} (safe : Safe log) (run : Runs log (play p a) res)
    (pass : a.check res) (stage : Stage d r bs)
    (same : stage.code.list stage.ys = p.list) (base : HayateBase.overBase stage.code stage.ys)
    (bridge : a.linked res stage) {u : Tuple r} (mem : u ∈ p.list)
    (claims : ∀ i j, stage.batch.req.claims i j =
      stage.batch.req.values (Trace.rows (d := d) u) d i j) :
    a.data.valid u := by
  refine a.recover p safe run pass mem ?_
  intro c j
  obtain ⟨cert⟩ := bridge c j
  exact HayateMatrix.recover cert base (same.symm ▸ mem) claims

end Proof
end
end FormalProof4FHE.HasteBoots.HayateProducts
