module
public import FormalProof4FHE.HasteBoots.HayateInteractive
public import FormalProof4FHE.HasteBoots.HayateMerkle

@[expose] public section
/-!
# PQ128 compiler inputs for the interactive verifier

This is the conjunction of a knowledge-state result and a numerical
estimate. The two use the same verifier, number of rounds, raw answer
alphabet and error. The estimate concerns the expression in the
compiler theorem, with the indexed ideal Merkle error terms. Applying
the compiler to an implementation is a separate reduction.
-/
namespace FormalProof4FHE.HasteBoots.HayateCompiler

open HayateInteraction (Game)
open HayateInteractive (game)
open HayateKnowledge (History bits)
open HayateRole (Role)
open HayateCircuit (Claim Reading)
open HayateExecution (bill)
open HayateCertified (Certificate)
open HayateHalting (Fits batch single)
open HayateNative (Batch Fused Prefixed Switching)
open HayatePublic (fused prefixed switching single16 single17 singleKey)
open HayateMerkle (charge Allocation)
open SaltedMerkle (merkleErrors)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

variable {M A P X Y P' X' Y' : Type} {k r d g j n r' d' g' j' n' : ℕ}
    {bs xs ys bs' xs' ys' : List Bool}

def Estimate (v : Game M A k bs) :=
  v.verifier.RRBR ∧ v.verifier.rounds ≤ 2^19 ∧
  Fintype.card HayateProfiles.Tape = 2^bits ∧
  ∀ t qV qDec qs nY : ℕ, t ≤ 2^64 → qV ≤ 2^64 → qDec ≤ 2^64 → qs ≤ 2^64 → nY ≤ 2^64 →
    (⨆ u : Allocation t, charge (merkleErrors (2^512) 21) (1 / ((2^266 : ℕ) : ℚ))
      v.verifier.rounds t qV qDec qs nY bits u) ≤ ENNReal.ofReal (1 / (2^128 : ℝ))

theorem estimate (v : Game M A k bs) (ok : v.verifier.RRBR)
    (size : v.verifier.rounds ≤ 2^19) : Estimate v := by
  refine ⟨ok,size,HayateKnowledge.alphabet,?_⟩
  intro t qV qDec qs nY ht hV hd hs hY
  exact HayateMerkle.pq128_sup (by positivity) le_rfl (size.trans (by decide))
    (le_trans (by decide) HayateKnowledge.enough) ht hV hd hs hY

theorem pq128 {v : P → Role r d g j n bs X Y xs ys}
    {w : P' → Role r' d' g' j' n' bs' X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    (a : Claim k → History M → P) (b : Claim k → History M → P')
    (left : Certificate main) (right : Certificate key)
    (hm : Fits (bill v)) (hk : Fits (bill w))
    (fixed : (game a b left right).bound) : Estimate (game a b left right) :=
  estimate _ (HayateInteractive.rrbr a b left right fixed)
    (HayateInteractive.rounds a b left right hm hk)

variable {h : ℕ}

theorem protocol16 (u : Batch) (a : Claim u.gates → History M → Fused u g)
    (b : Claim u.gates → History M → Switching u h)
    (fixed : (game a b (fused u) (switching u)).bound) :
    Estimate (game a b (fused u) (switching u)) :=
  pq128 a b _ _ (batch u).1 (batch u).2.2 fixed

theorem protocol17 (u : Batch) (a : Claim u.gates → History M → Prefixed u g)
    (b : Claim u.gates → History M → Switching u h)
    (fixed : (game a b (prefixed u) (switching u)).bound) :
    Estimate (game a b (prefixed u) (switching u)) :=
  pq128 a b _ _ (batch u).2.1 (batch u).2.2 fixed

theorem one16 (a : Claim 1 → History M → HayateSingle.Fused g)
    (b : Claim 1 → History M → HayateSingle.Switching h)
    (fixed : (game a b single16 singleKey).bound) :
    Estimate (game a b single16 singleKey) :=
  pq128 a b _ _ single.1 single.2.2 fixed

theorem one17 (a : Claim 1 → History M → HayateSingle.Prefixed g)
    (b : Claim 1 → History M → HayateSingle.Switching h)
    (fixed : (game a b single17 singleKey).bound) :
    Estimate (game a b single17 singleKey) :=
  pq128 a b _ _ single.2.1 single.2.2 fixed

end
end FormalProof4FHE.HasteBoots.HayateCompiler
