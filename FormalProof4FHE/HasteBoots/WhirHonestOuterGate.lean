module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveOutput

@[expose] public section
/-! The gate extraction bound suffices for a registered output. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestOuterGate
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptiveOutput (RegisteredAt)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirPbsRelation (Claim result)
noncomputable section

def price (pow18 : Bool) (q n : ℕ) := WhirGateTransfer.budget q n +
  WhirRoundChain.price q (if pow18 then 18 else 17)

theorem numeric (pow18 : Bool) (q n : ℕ) (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) :
    price pow18 q n ≤ 1 / 2^81 := by
  have cap := WhirHonestAdaptiveState.reserve (gl := 0) (gr := 0) pow18 q hq hn
    (by decide) (by decide)
  exact le_trans le_add_self (le_trans le_self_add cap)

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)

theorem sound (guarded : WhirHonestNonceScope.Guarded pre) (hq : q ≤ 2^46)
    (x : Claim) (reg : ∀ st, RegisteredAt (choose st) x) :
    ∃ e : Set World, law e ≤ price pow18 q n ∧ ∀ w ∉ e, ∀ v,
      (history (step k) q (program pow18 pr ctx q pre choose) w).1 = .inr (some v) →
      x.output = result x := by
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveOpening.machine pow18 pr ctx q pre choose guarded hq
  refine ⟨e,se,?_⟩
  rintro w out ⟨a,p,o⟩ hit
  obtain ⟨⟨_,ext,_,_,zero,gates⟩,_⟩ := he w out a p o hit
  exact WhirPbsRelation.correct (a := ext.base 0) (g := ext.base 3)
    ⟨zero,gates⟩ (reg (answer pre w) a)

end
end FormalProof4FHE.HasteBoots.WhirHonestOuterGate
