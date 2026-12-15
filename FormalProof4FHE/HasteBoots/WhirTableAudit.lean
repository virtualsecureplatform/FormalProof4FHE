module
public import FormalProof4FHE.HasteBoots.WhirTableWire

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTableAudit
noncomputable section
open WhirStageReader (Spec planAt)
open WhirMainStages (Machine)
open WhirRootRegistration (Registry packets)
open WhirTableWire (Layout layout Payload wire group_limit)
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
    (lg : Digest → Layout gl rl) (rg : Digest → Layout gr rr)

variable (x y : Machine k q) (lc rc : Digest)

open WhirRootRegistration (root)
open WhirForkExecution (Check)
open WhirPacketMass (logOf)
open WhirPreludeCases (tape)


open WhirWireAudit (prog Report)
open WhirFinishedAudit (verifier)
variable (dl : (a : Parent) → Payload (lg (root a)).tables)
    (dr : (a : Parent) → Payload (rg (root a)).tables)

theorem verified
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140)
    (fl : (planAt l pr).Admissible gl) (fr : (planAt z pr).Admissible gr) :
    let lhs := fun d => layout (lg d)
    let rhs := fun d => layout (rg d)
    let wl := fun a => wire (lg (root a)) (dl a)
    let wr := fun a => wire (rg (root a)) (dr a)
    let run := prog l z pow18 pr q fuel attempts mode reg ctx lhs rhs x y lc rc wl wr
    ∃ exc : Set World, law exc ≤ 1 / 2^80 ∧
      ∀ w ∉ exc, ∀ a p (o : Output k),
        (OracleProgram.run (verifier l z pow18 pr q fuel attempts mode reg ctx lhs rhs x y lc rc wl wr)
          (WhirSharedMachine.shared w)).run.1 = some (a,p,o) →
        Report (index := index) l z pow18 pr q fuel attempts reg ctx lhs rhs run w a p o ∧
          WhirStageAudit.Pair l z pr fuel (packets reg) a w (history (step k) q run w).2 := by
  intro lhs rhs wl wr run
  exact WhirFinishedAudit.verified l z pow18 pr q fuel attempts mode reg ctx lhs rhs x y lc rc wl wr
    hq hn (group_limit (lg 0) l pr fl) (group_limit (rg 0) z pr fr) fl.1 fr.1

end
end FormalProof4FHE.HasteBoots.WhirTableAudit
