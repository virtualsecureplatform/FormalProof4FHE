module
public import FormalProof4FHE.HasteBoots.WhirDigestFinish
public import FormalProof4FHE.HasteBoots.WhirLoggedAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFinishedAudit
noncomputable section
open WhirStageReader (Spec planAt)
open WhirMainStages (Machine)
open WhirRootRegistration (Registry packets)
open WhirLiftCache (Groups)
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
    (lg : Digest → Groups gl rl) (rg : Digest → Groups gr rr)

variable (x y : Machine k q) (lc rc : Digest)

open WhirRootRegistration (root)
open WhirForkExecution (Check)
open WhirPacketMass (logOf)
open WhirPreludeCases (tape)

variable (wl : (a : Parent) → WhirMainWire.Wire (lg (root a)))
    (wr : (a : Parent) → WhirMainWire.Wire (rg (root a)))

open WhirLoggedColumns (Complete logged Agree rows masks)
open WhirWireAudit (binding prog release Report)

open WhirDigestFinish (finish missing entry)
open WhirSharedMachine (shared)
open OracleProgram (run)

def select {S : Type} (res : S ⊕ Option (WhirForkVerifier.Result k))
    (old : WhirMultiProof.Cache) : Option (WhirForkVerifier.Result k) :=
  match res with
  | .inr (some out) =>
    if binding l z pr reg lg rg lc rc wl wr out.1 old then some out else none
  | _ => none

def verifier : Check (WhirForkVerifier.Result k) :=
  finish (step k) (prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr) q
    (select l z pr reg lg rg lc rc wl wr)

theorem run_eq (w : World) :
    let machine := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
    let obs := (history (step k) q machine w).2
    (run (verifier l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr) (shared w)).run =
      (release l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr (logOf (step k) machine q w),
        obs ++ (missing obs).map (entry w)) := by
  intro machine obs
  have h := WhirDigestFinish.exact_run (step k) machine q
    (select l z pr reg lg rg lc rc wl wr) w
  dsimp only at h
  unfold verifier
  rw [h]
  obtain ⟨hist,same⟩ := WhirMerkleCache.stable (step k) machine (le_refl q) w _
    (WhirPacketMass.restore (step k) machine q w)
  unfold release
  dsimp only
  rw [hist,same]
  have agree := WhirDigestFinish.agreement (step k) machine q w
  cases (history (step k) q machine w).1 with
  | inl _ => rfl
  | inr x =>
    cases x with
    | none => rfl
    | some out =>
      simp only [obs,select,WhirLoggedAudit.binding_iff l z pr reg lg rg lc rc wl wr out.1 agree]

theorem calls (w : World) :
    (run (verifier l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr) (shared w)).run.2.length ≤ 2*q :=
  WhirDigestFinish.length _ _ _ _ _

theorem verified
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
    ∃ exc : Set World, law exc ≤ 1 / 2^80 ∧
      ∀ w ∉ exc, ∀ a p (o : Output k),
        (OracleProgram.run (verifier l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr) (WhirSharedMachine.shared w)).run.1 =
          some (a,p,o) →
        Report (index := index) l z pow18 pr q fuel attempts reg ctx lg rg run w a p o ∧
          WhirStageAudit.Pair l z pr fuel (packets reg) a w (history (step k) q run w).2 := by
  obtain ⟨exc,sz,sound⟩ := WhirWireAudit.localBound l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr hq hn hl hr fl fr
  intro run
  refine ⟨exc,sz,?_⟩
  intro w out a p o ok
  have h := run_eq l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w
  dsimp only at h
  rw [h] at ok
  exact sound w out a p o ok

end
end FormalProof4FHE.HasteBoots.WhirFinishedAudit
