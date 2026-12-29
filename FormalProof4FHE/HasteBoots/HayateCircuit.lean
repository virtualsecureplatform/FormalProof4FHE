module
public import FormalProof4FHE.HasteBoots.HayateRotation
public import FormalProof4FHE.HasteBoots.HayateSwitch

@[expose] public section
/-!
# From the two registered roles to canonical PBS evaluation

The registration checks only the interpretation of individual
columns, inputs, outputs and lookup tables. It does not ask for
the identities verified by sumcheck, GKR or the two openings.
Every gate reads the same recovered word in a role. The registrations
of the two roles refer to the very same public handoff vector.
-/
namespace FormalProof4FHE.HasteBoots.HayateCircuit

open HayateGate HayateNative
open HayateRole (Result Role)
open HayateTransform (Pair)
open Protocol15BatchSecurity (GoldPbsBatchInstance GoldPbsBatchOutput GoldPbsBatchCorrect
  GoldPbsBatchExtracts)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

structure Claim (k : ℕ) where
  statement : GoldPbsBatchInstance k
  handoff : Fin k → Pair
  outputs : GoldPbsBatchOutput k

variable {k g j n r d : ℕ} {b : Batch} {bs xs ys : List Bool} {X Y P : Type}

namespace Claim
variable (c : Claim k)

def main := ∀ i, blind (c.statement.gate i) (c.handoff i)
def key := ∀ i, switched (c.statement.gate i) (c.handoff i) (c.outputs i)
def correct := GoldPbsBatchCorrect k c.statement c.outputs
def extracted := GoldPbsBatchExtracts k c.statement c.outputs

def faithful := ∀ i, HayateGate.faithful (c.statement.gate i) (c.handoff i) (c.outputs i)

theorem faithful_of (hm : c.main) (hk : c.key) : c.faithful :=
  fun i => HayateGate.recover (hm i) (hk i)

theorem result (h : c.faithful) : c.correct ∧ c.extracted :=
  ⟨fun i => (h i).result.1,fun i => (h i).result.2⟩

theorem finish (hm : c.main) (hk : c.key) : c.correct ∧ c.extracted :=
  c.result (c.faithful_of hm hk)

end Claim

/-- The semantic interpretation is supplied at the actual early
    transcript, including any registration data chosen after a draw. -/
structure Reading (v : P → Role r d g j n bs X Y xs ys) (goal : Claim k → Prop) where
  registered : P → X → Claim k → Prop
  recover : ∀ a (z : Result X Y j n) c, registered a z.x c → (v a).valid z → goal c

def fusedRegistered (a : Fused b g) (x : HayateProducts.Result 17) (c : Claim b.gates) :=
  ∀ u ∈ a.pool.list, ∀ i, HayateRotation.FusedMap a.shared.data (a.backend.registry x).data
    (a.gates i) u i (c.statement.gate i) (c.handoff i)

def prefixRegistered (a : Prefixed b g) (x : HayateProducts.Result 17) (c : Claim b.gates) :=
  ∀ u ∈ a.pool.list, ∀ i, HayateRotation.PrefixMap a.shared.data (a.backend.registry x).data
    a.extra.mono (a.extra.finalSum i) u i (c.statement.gate i) (c.handoff i)

def switchingRegistered (a : Switching b g) (x : KeyOut b.gates) (c : Claim b.gates) :=
  ∀ u ∈ a.pool.list, ∀ i, HayateSwitch.Registered a.shared.data (a.backend.registry x).data
    (a.input i) (a.extracts i) u i (c.statement.gate i) (c.handoff i) (c.outputs i)

def fused (b : Batch) : Reading (fusedRole (g := g) b) (@Claim.main b.gates) where
  registered := fusedRegistered
  recover := by
    rintro a z c h ⟨u,mem,hm,hs,hl,_⟩ i
    exact HayateRotation.fused (h u mem i) hm hs (hl i).1 (hl i).2

def prefixLayout (b : Batch) : Reading (prefixRole (g := g) b) (@Claim.main b.gates) where
  registered := prefixRegistered
  recover := by
    rintro a z c h ⟨u,mem,hm,hs,hl,_⟩ i
    exact HayateRotation.prefixed (h u mem i) hm hs hl.1 (hl.2 i)

def switching (b : Batch) : Reading (keyRole (g := g) b) (@Claim.key b.gates) where
  registered := switchingRegistered
  recover := by
    rintro a z c h ⟨u,mem,hm,hs,hl,_⟩ i
    exact HayateSwitch.recover (h u mem i) hm.2 hs (hm.1 i ()) (hl i)

end
end FormalProof4FHE.HasteBoots.HayateCircuit
