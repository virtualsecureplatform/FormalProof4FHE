module
public import FormalProof4FHE.HasteBoots.HayateTableQuery
public import FormalProof4FHE.HasteBoots.HayateFinding

@[expose] public section
/-!
# A quantum adversary with two independent random functions

One layer queries the challenge table, applies a private contraction,
queries the shared 512-bit hash table and applies a private contraction.
Private operations can change all visible registers. In particular the
two queries can be entangled and the hash address can depend on the
answer to the challenge. The query count includes any verifier calls
made before the final measurement.
-/
namespace FormalProof4FHE.HasteBoots.HayateTwoOracles

open NativeRootMessage (Digest)
open HayateWave (Wave amp mass)
open HayateChallenge (Box permute linear extension)
open HayateSide (Visible Memory Space)
open HayatePurification (Hash wrap)
open HayateLayer (Map)
open HayateSupport (sparse)
open HayateHybrid (Circuit)
open Matrix Quantum
open scoped Matrix.Norms.L2Operator Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

structure Op (V : Type) [Fintype V] [DecidableEq V] where
  matrix : Matrix V V ℂ
  small : ‖matrix‖ ≤ 1

structure Program (D Y X B : Type) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] where
  init : Wave (Visible X B)
  small : amp init ≤ 1
  gate : ℕ → Box D Y (Visible X B)
  before : ℕ → Op (Visible X B)
  after : ℕ → Op (Visible X B)

namespace Program

variable {D Y X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (a : Program D Y X B)

def first (f : D → Y) (j : ℕ) (v : Wave (Visible X B)) :=
  (a.before j).matrix *ᵥ ((permute ((a.gate j).act f)).apply v)

def run (f : D → Y) (H : Hash X) : ℕ → Wave (Visible X B)
  | 0 => a.init
  | j+1 => (a.after j).matrix *ᵥ HayateTableQuery.ask H (a.first f j (run f H j))

def localOp (A : Op (Visible X B)) : Map (Space X B) :=
  extension (linear A.matrix A.small)

def side (q j : ℕ) : Map (Space X B) :=
  (localOp (a.after j)).after ((HayateSide.move X B q).after (localOp (a.before j)))

variable [DecidableEq D]

def joint (q : ℕ) : Circuit D Y (Space X B) where
  init := wrap (fun _ => a.init)
  small := by rw [amp,HayatePurification.constant]; exact a.small
  gate j := (a.gate j).step (a.side q j)

theorem simulation (f : D → Y) (q j : ℕ) (le : j ≤ q) :
    (a.joint q).run f j = wrap (fun h => a.run f h j) ∧
      sparse j ((a.joint q).run f j) := by
  induction j with
  | zero =>
    refine ⟨rfl,?_⟩
    intro i hi
    change wrap (fun _ => a.init) i = 0
    have ne : i.2 ≠ Database.empty := by
      intro e
      rw [e,Database.size_empty] at hi
      omega
    rw [HayatePurification.empty,ite_eq_right ne]
  | succ j ih =>
    obtain ⟨eq,thin⟩ := ih (by omega)
    let a1 := extension (H := Memory X) (permute ((a.gate j).act f))
    let v := (localOp (a.before j)).apply (a1.apply ((a.joint q).run f j))
    have hv : sparse j v := HayateSupport.external (HayateSupport.external thin _) _
    have same : v = wrap (fun h => a.first f j (a.run f h j)) := by
      unfold v localOp a1
      rw [eq,HayatePurification.permutation,HayatePurification.operator]
      rfl
    have step : (a.joint q).run f (j+1) =
        (localOp (a.after j)).apply (HayateSupport.call (compressedOracle X Digest) v) :=
      congrArg (localOp (a.after j)).apply (HayateSupport.exact hv le)
    rw [step]
    refine ⟨?_,HayateSupport.external (HayateSupport.next hv) _⟩
    rw [same,HayateTableQuery.query,localOp,HayatePurification.operator]
    rfl

theorem simulated (f : D → Y) (q : ℕ) :
    (a.joint q).run f q = wrap (fun h => a.run f h q) :=
  (a.simulation f q q le_rfl).1

theorem unit_mass (f : D → Y) (q : ℕ) :
    mass (wrap (fun h => a.run f h q)) ≤ 1 := by
  have h := pow_le_pow_left₀ (HayateWave.pos _) ((a.joint q).size f q) 2
  rwa [a.simulated,HayateWave.square,one_pow] at h

end Program
end
end FormalProof4FHE.HasteBoots.HayateTwoOracles
