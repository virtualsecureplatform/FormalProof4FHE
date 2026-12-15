module
public import FormalProof4FHE.HasteBoots.WhirPlanBudget

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCheckedAudit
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
    (u : WhirTableInput.Side gl) (v : WhirTableInput.Side gr)

variable (x y : Machine k q) (lc rc : Digest)

open WhirRootRegistration (root)
open WhirForkExecution (Check)
open WhirPacketMass (logOf)
open WhirPreludeCases (tape)


open WhirWireAudit (prog Report)
open WhirTableInput (passes parsed groups payload)
open WhirSharedMachine (shared)
open WhirForkVerifier (Result)

open WhirPlanBudget (preflight preflight_iff)

def verifier : Check (Result k) :=
  if preflight l z q n then
    WhirInputAudit.verifier l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc
  else .pure none

theorem run_eq (w : World) :
    (OracleProgram.run (verifier l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc)
      (shared w)).run =
      if preflight l z q n then
        (OracleProgram.run (WhirInputAudit.verifier l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc)
          (shared w)).run
      else (none,[]) := by
  unfold verifier
  split <;> rfl

theorem calls (w : World) :
    (OracleProgram.run (verifier l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc)
      (shared w)).run.2.length ≤ 2^47 := by
  rw [run_eq]
  split
  next h =>
    have qcap := ((preflight_iff l z pr q n).mp h).1
    exact (WhirInputAudit.calls l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc w).trans
      (by omega)
  · exact Nat.zero_le _

theorem verified :
    ∃ exc : Set World, law exc ≤ 1 / 2^80 ∧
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
            WhirStageAudit.Pair l z pr fuel (packets reg) a w (history (step k) q run w).2 := by
  by_cases ok : preflight l z q n = true
  · obtain ⟨hq,hn,fl,fr⟩ := (preflight_iff l z pr q n).mp ok
    rw [verifier,ite_eq_left ok]
    exact WhirInputAudit.verified l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc hq
      (WhirCausalVerifier.ledger_limit hq hn) fl.admissible fr.admissible
  · refine ⟨∅,by simp,?_⟩
    intro w _ a p o accept
    rw [run_eq,ite_eq_right ok] at accept
    contradiction

/-- For previously valid families the checked verifier preserves the
entire observation list and result, including failed executions. -/
theorem unchanged (w : World) (ok : preflight l z q n = true)
    (hl : ∀ d, passes u rl d = true) (hr : ∀ d, passes v rr d = true) :
    (OracleProgram.run (verifier l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc)
      (shared w)).run =
    (OracleProgram.run (WhirFinishedAudit.verifier l z pow18 pr q fuel attempts mode reg ctx
      (fun d => layout (parsed u rl d (hl d))) (fun d => layout (parsed v rr d (hr d)))
      x y lc rc
      (fun a => wire (parsed u rl (root a) (hl _)) (u.data a))
      (fun a => wire (parsed v rr (root a) (hr _)) (v.data a))) (shared w)).run := by
  have left := (parsed u rl 0 (hl 0)).valid.nonempty
  have right := (parsed v rr 0 (hr 0)).valid.nonempty
  rw [run_eq,ite_eq_left ok,WhirInputAudit.verifier]
  split
  next h =>
    rw [WhirInputAudit.screened]
    have drop (b : Option (Result k)) :
        b.filter (fun out => WhirInputAudit.allow u v rl rr out.1) = b := by
      cases b <;> simp [WhirInputAudit.allow,hl,hr]
    simp only [drop,Prod.mk.eta]
    have lcomp : (fun d => WhirTableInput.compile u rl d h.1) =
        (fun d => ⟨layout (parsed u rl d (hl d)),wire (parsed u rl d (hl d))⟩) :=
      funext fun d => WhirTableInput.compiled u rl d h.1 (hl d)
    have rcomp : (fun d => WhirTableInput.compile v rr d h.2) =
        (fun d => ⟨layout (parsed v rr d (hr d)),wire (parsed v rr d (hr d))⟩) :=
      funext fun d => WhirTableInput.compiled v rr d h.2 (hr d)
    let eval := fun
        (L : (d : Digest) → Σ G : WhirLiftCache.Groups gl rl, Payload (u.tables d) → WhirMainWire.Wire G)
        (R : (d : Digest) → Σ G : WhirLiftCache.Groups gr rr, Payload (v.tables d) → WhirMainWire.Wire G) =>
      WhirFinishedAudit.verifier l z pow18 pr q fuel attempts mode reg ctx
        (fun d => (L d).1) (fun d => (R d).1) x y lc rc
        (fun a => (L (root a)).2 (u.data a)) (fun a => (R (root a)).2 (v.data a))
    unfold WhirInputAudit.base
    apply congrArg (fun c : Check (Result k) => (OracleProgram.run c (shared w)).run)
    have eq := congrArg₂ eval lcomp rcomp
    dsimp only [eval] at eq
    unfold payload groups
    exact eq
  next h => exact (h ⟨left,right⟩).elim

end
end FormalProof4FHE.HasteBoots.WhirCheckedAudit
