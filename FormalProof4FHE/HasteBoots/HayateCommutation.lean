module
public import FormalProof4FHE.HasteBoots.HayateDatabase
public import VCVio.Quantum.Oracle.Compressed.CommutatorSharp

@[expose] public section
/-!
# One quantum query and a shared-database measurement

A probe can control a unitary on a separate response register. This
bounds the change from moving it across a truncated compressed-oracle
query. The constant is for the squared operator norm. Neither a
classical query trace nor a separate oracle per tree is assumed.
-/
namespace FormalProof4FHE.HasteBoots.HayateCommutation

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open HayateDatabase (Probe)
open Quantum Matrix OracleSpec
open scoped Classical ENNReal Kronecker Matrix.Norms.L2Operator
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

abbrev Port (X : Type) := (X × Digest) × Database X Digest
abbrev Joint (X B : Type) := Matrix (Port X × B) (Port X × B) ℂ

variable {X A B : Type} {n : ℕ} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (enc : X ↪ Input) (p : Probe A n) (t : ℕ)

def unit (X B : Type) [Fintype X] [DecidableEq X] [DecidableEq B] (t : ℕ) : Joint X B :=
  truncatedOracle X Digest t ⊗ₖ (1 : Matrix B B ℂ)

def measure (U : Option A → Matrix B B ℂ) : Joint X B :=
  labelControlled (fun a => p.label enc a.1.2)
    (fun i => (1 : Matrix (Port X) (Port X) ℂ) ⊗ₖ U i)

variable [UniformAnswerMeasure (X →ₒ Digest)]

theorem controlled (V : Option A → Joint X B)
    (preserve : ∀ i a b, V i a b ≠ 0 → p.label enc a.1.2 = p.label enc b.1.2)
    (valid : ∀ i, V i ∈ unitaryGroup _ ℂ)
    (commute : ∀ i, V i * unit X B t = unit X B t * V i) :
    let M := labelControlled (fun a => p.label enc a.1.2) V
    ‖M * unit X B t - unit X B t * M‖ ^ 2 ≤ 24 * (((t+n : ℕ) : ℝ) / 2^512) :=
  (l2_opNorm_commutator_truncatedOracle_sq_le_twentyFour_mul
    (p.label enc) t preserve valid commute).trans
      (mul_le_mul_of_nonneg_left (p.real_bound enc t) (by norm_num))

theorem purified (U : Option A → Matrix B B ℂ) (valid : ∀ i, U i ∈ unitaryGroup B ℂ)
    (ht : t ≤ 2 * (2^64+2^40)) (hn : n ≤ 2^40) :
    ‖measure enc p U * unit X B t - unit X B t * measure enc p U‖ ^ 2 ≤ 1/2^442 :=
  (l2_opNorm_commutator_purifiedMeasurement_sq_le_twentyFour_mul
    (p.label enc) t valid).trans (p.numeric enc ht hn)

end
end FormalProof4FHE.HasteBoots.HayateCommutation
