module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowPrice
public import FormalProof4FHE.HasteBoots.WhirHonestOuterRun

@[expose] public section
/-! Lift a completed primary run and charge its linear test only in that run. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowGate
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

open WhirHonestOuterRun (core lift reindex)
open WhirHonestWindowPrice (price)
open WhirHonestAdaptivePlan (cost)

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)

theorem sound (guarded : WhirHonestNonceScope.Guarded pre) (hq : q ≤ 2^46)
    (x : Claim) (reg : ∀ st, RegisteredAt (choose st) x) :
    ∃ e : Set World, law e ≤ price pow18 q b n ∧ ∀ w ∉ e, cost pre w + b ≤ q → ∀ v,
      (history (step k) b (core pow18 pr ctx b (choose (answer pre w))) w).1 = .inr (some v) →
      x.output = result x := by
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveOpening.machineWindow pow18 pr ctx q pre choose b guarded hq
  refine ⟨e,se,?_⟩
  rintro w out room ⟨a,p,o⟩ hit
  have full := lift pow18 pr ctx b pre choose w _ q room hit
  rw [reindex pow18 pr ctx b q] at hit
  have fit := WhirHonestWindowTrials.suffix pre q b
    (fun x => core pow18 pr ctx q (choose x)) w
    (((WhirPrefixCongruence.done b _).mp hit).1)
  obtain ⟨⟨_,ext,_,_,zero,gates⟩,_⟩ := he w out (.inr fit) a p o full
  exact WhirPbsRelation.correct (a := ext.base 0) (g := ext.base 3)
    ⟨zero,gates⟩ (reg (answer pre w) a)

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowGate
