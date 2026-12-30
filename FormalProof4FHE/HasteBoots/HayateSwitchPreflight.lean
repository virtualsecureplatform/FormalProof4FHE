module
public import FormalProof4FHE.HasteBoots.HayateSwitchSlices

@[expose] public section
/-! Preflight for the Rust arrays. Each stage checks its own reply
and polynomial counts. The first round's polynomial vector must be empty
even when the initial oracle has several rows. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}


structure Public where
  role : Bool
  mode : Mode
  root : Digest
  weights : List Sextic
  targets : List Sextic

def Round.sizes (x : Round) := (x.answers.val.length,x.polys.val.length)
def dimensions (p : Plan K) (start : Bool) := (2^p.d*p.t,if start then 0 else p.d)

def schedule : {p : Plan K} → Route p → Bool → List (ℕ × ℕ)
  | p,.last _,start => [dimensions p start]
  | p,.step _ t,start => dimensions p start :: schedule t false

def terminal : {p : Plan K} → Route p → ℕ
  | p,.last _ => p.k
  | _,.step _ t => terminal t

def preflight (r : Route p) (arg : Public) (pf : Proof) :=
  arg.targets.length = 2^p.d ∧ arg.weights.length = p.k ∧
  pf.rounds.val.length = (schedule r true).length ∧
  pf.roots.val.length = (schedule r true).length - 1 ∧
  pf.table.val.length = terminal r ∧
  ∀ pair ∈ pf.rounds.val.zip (schedule r true), pair.1.sizes = pair.2

theorem zip_iff {xs : List Round} {ys : List (ℕ × ℕ)} :
    xs.length = ys.length ∧ (∀ pair ∈ xs.zip ys, pair.1.sizes = pair.2) ↔
      xs.map Round.sizes = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq,List.zip_cons_cons,List.forall_mem_cons,
        List.map_cons,List.cons.injEq,← ih]
      exact and_left_comm

theorem preflight_iff {r : Route p} {arg : Public} {pf : Proof} :
    preflight r arg pf ↔
      arg.targets.length = 2^p.d ∧ arg.weights.length = p.k ∧
      pf.roots.val.length = (schedule r true).length - 1 ∧
      pf.table.val.length = terminal r ∧ pf.rounds.val.map Round.sizes = schedule r true := by
  rw [preflight,← zip_iff]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,d,e,c,f⟩,fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,e,c,d,f⟩⟩

theorem present (r : Route p) (start : Bool) : schedule r start ≠ [] := by
  cases r <;> simp [schedule]

theorem first_sizes {r : Route p} {start : Bool} {x : Round} {xs : List Round}
    (eq : (x::xs).map Round.sizes = schedule r start) :
    x.answers.val.length = 2^p.d*p.t ∧ x.polys.val.length = (if start then 0 else p.d) := by
  cases r <;> simp only [List.map_cons,schedule,List.cons.injEq] at eq <;>
    exact Prod.mk.inj eq.1

theorem live_shape (a : Setup) :
    schedule (switching (E := K) liveRoots a) true = [(4,0),(48,3)] ∧
    terminal (switching (E := K) liveRoots a) = 256 ∧
    schedule (rotation (E := K) liveRoots a) true = [(48,0),(112,4),(112,4),(48,3)] ∧
    terminal (rotation (E := K) liveRoots a) = 128 := by
  simp only [switching,rotation,schedule,dimensions,terminal,plan]
  decide +kernel

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
