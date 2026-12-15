module
public import FormalProof4FHE.HasteBoots.WhirStageDimensions
public import FormalProof4FHE.HasteBoots.WhirInputAudit
public import FormalProof4FHE.HasteBoots.WhirProbeJoint

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirInputJoint
noncomputable section
open WhirStageReader (Spec planAt)
open WhirMainStages (Machine)
open WhirRootRegistration (Registry packets)
open WhirTableWire (Layout layout Payload wire)
open WhirAuxFork (Parent)
open scoped Classical
open MeasureTheory
open WhirLookupRegistration (Setup)
variable {br ks : Setup} {n m k gl gr rl rr : ℕ}

open InputIndexedOracle NativeTranscript
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkVerifier (Wire Output)

open WhirRepresentative (step)
variable {index pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel attempts : ℕ)
    (mode : Prelude br ks index k) (reg : Registry l z br ks n m k) (ctx : Digest)
    (u : WhirTableInput.Side gl) (v : WhirTableInput.Side gr)

variable (x y : Machine k q) (lc rc : Digest)

open WhirRootRegistration (root)
open WhirForkExecution (Check)
open WhirPacketMass (logOf)
open WhirPreludeCases (tape)


open WhirWireAudit (prog Report)
open WhirTableInput (passes parsed groups payload)
open WhirSharedMachine (shared)
open WhirInputAudit (accepted verifier base)

def GuaranteeAt (bound : ENNReal) :=
    ∃ exc : Set World, law exc ≤ bound ∧
      ∀ w ∉ exc, ∀ a p (o : Output k),
        (OracleProgram.run (verifier l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc)
          (shared w)).run.1 = some (a,p,o) →
        ∃ (hl : passes u rl (root a) = true) (hr : passes v rr (root a) = true),
          let left := (parsed u rl (root a) hl).valid.nonempty
          let right := (parsed v rr (root a) hr).valid.nonempty
          let lhs := groups u rl left
          let rhs := groups v rr right
          let run := prog l z pow18 pr q fuel attempts mode reg ctx lhs rhs x y lc rc
            (payload u rl left) (payload v rr right)
          Report (index := index) l z pow18 pr q fuel attempts reg ctx lhs rhs run w a p o ∧
            WhirStageAudit.Pair l z pr fuel (packets reg) a w (history (step k) q run w).2 ∧
            WhirCausalVerifier.RoundReport pow18 pr q fuel (WhirStageReader.stages l z (packets reg))
              ctx run w a p o

abbrev Guarantee := GuaranteeAt l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc (1 / 2^80)

theorem priced
    (hq : q ≤ 2^46)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    {bound : ENNReal} (cap : gl ≤ 2^64 → gr ≤ 2^64 → WhirGuardPrice.price q n gl gr pow18 ≤ bound) :
    GuaranteeAt l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc bound := by
  have acc := accepted l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc
  by_cases good : 0 < gl ∧ 0 < gr
  · obtain ⟨exc,sz,sound⟩ := WhirProbeJoint.wireAt l z pow18 pr q fuel attempts mode reg ctx
      (groups u rl good.1) (groups v rr good.2) x y lc rc
      (payload u rl good.1) (payload v rr good.2)
      hq fl fr cap
    refine ⟨exc,sz,?_⟩
    intro w out a p o ok
    obtain ⟨_,_,run,hl,hr⟩ := (acc _ _).mp ok
    have eq := WhirFinishedAudit.run_eq l z pow18 pr q fuel attempts mode reg ctx
      (groups u rl good.1) (groups v rr good.2) x y lc rc
      (payload u rl good.1) (payload v rr good.2) w
    dsimp only at eq
    unfold base at run
    rw [eq] at run
    exact ⟨hl,hr,sound w out a p o run⟩
  · refine ⟨∅,by rw [measure_empty]; exact zero_le,?_⟩
    intro w _ a p o ok
    obtain ⟨lp,rp,_,_,_⟩ := (acc _ _).mp ok
    exact (good ⟨lp,rp⟩).elim


theorem verified
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc := by
  exact priced l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc hq fl fr
    (WhirGuardPrice.wide pow18 hq hn)

open WhirStageDimensions (emptyStages by_size)
open WhirStageOffsets (stageSize)

/-- Derive the ledger product and both degree conditions from sizes alone. -/
theorem by_sizes (hq : q ≤ 2^46) (hn : n < 2^64)
    (sl : (∑ i, stageSize l.shape i) + (emptyStages l.shape).card ≤ 2^48 + 1)
    (sr : (∑ i, stageSize z.shape i) + (emptyStages z.shape).card ≤ 2^48 + 1) :
    Guarantee l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc :=
  verified l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc hq
    (WhirCausalVerifier.ledger_u64 hq hn) (by_size l pr sl) (by_size z pr sr)

end
end FormalProof4FHE.HasteBoots.WhirInputJoint
