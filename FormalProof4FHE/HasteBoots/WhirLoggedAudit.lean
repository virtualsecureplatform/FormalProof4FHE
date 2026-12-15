module
public import FormalProof4FHE.HasteBoots.WhirWireAudit
public import FormalProof4FHE.HasteBoots.WhirLoggedColumns

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLoggedAudit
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

/-- Only the ordinary machine result and its recorded observations are used. -/
def filterResult {S : Type} (res : S ⊕ Option (WhirForkVerifier.Result k))
    (obs : List Observation) : Option (WhirForkVerifier.Result k) :=
  match res with
  | .inr (some out) =>
    if Complete obs ∧ binding l z pr reg lg rg lc rc wl wr out.1 (logged obs)
    then some out else none
  | _ => none

omit [NeZero k] in
theorem filter_iff {S : Type} (res : S ⊕ Option (WhirForkVerifier.Result k))
    (obs : List Observation) (out : WhirForkVerifier.Result k) :
    filterResult l z pr reg lg rg lc rc wl wr res obs = some out ↔
      Complete obs ∧ res = .inr (some out) ∧ binding l z pr reg lg rg lc rc wl wr out.1 (logged obs) := by
  cases res with
  | inl _ => simp [filterResult]
  | inr ret =>
    cases ret with
    | none => simp [filterResult]
    | some v =>
      simp only [filterResult,Sum.inr.injEq,Option.some.injEq]
      split_ifs with h
      · simp only [Option.some.injEq]
        exact ⟨by rintro rfl; exact ⟨h.1,rfl,h.2⟩,fun ok => ok.2.1⟩
      · constructor
        · intro no
          contradiction
        · rintro ⟨all,rfl,b⟩
          exact (h ⟨all,b⟩).elim

omit [NeZero k] in
theorem binding_iff (a : Parent) {old final : WhirMultiProof.Cache} (same : Agree old final) :
    binding l z pr reg lg rg lc rc wl wr a old ↔ binding l z pr reg lg rg lc rc wl wr a final := by
  simp only [binding,WhirMainWire.Bound,rows same,masks same]

def result (w : World) :=
  let h := history (step k) q (prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr) w
  filterResult l z pr reg lg rg lc rc wl wr h.1 h.2

theorem exact_result (w : World) (a : Parent) (p : Wire k) (o : Output k) :
    let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
    result l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w = some (a,p,o) ↔
      Complete (history (step k) q run w).2 ∧
      release l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr (logOf (step k) run q w) = some (a,p,o) := by
  intro run
  have rel := WhirWireAudit.release_iff l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w a p o
  dsimp only at rel
  rw [rel]
  unfold result
  dsimp only
  rw [filter_iff]
  apply and_congr_right
  intro all
  exact and_congr_right fun _ => binding_iff l z pr reg lg rg lc rc wl wr a
    (WhirLoggedColumns.read (step k) run q w all)

theorem localBound
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    let run := prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr
    ∃ exc : Set World, law exc ≤ 1 / 2^80 ∧
      ∀ w ∉ exc, ∀ a p (o : Output k),
        result l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w = some (a,p,o) →
        Report (index := index) l z pow18 pr q fuel attempts reg ctx lg rg run w a p o ∧
          WhirStageAudit.Pair l z pr fuel (packets reg) a w (history (step k) q run w).2 := by
  obtain ⟨exc,sz,sound⟩ := WhirWireAudit.localBound l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr hq hn hl hr fl fr
  intro run
  exact ⟨exc,sz,fun w out a p o ok =>
    sound w out a p o (((exact_result l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w a p o).mp ok).2)⟩

/-- The monitor sees exactly the bounded run's log. It has no oracle
commands of its own and suppresses incomplete or inconsistent results. -/
def verifier : Check (WhirForkVerifier.Result k) :=
  WhirLookupRegistration.monitor
    (OracleMachine.take (step k) q (prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr))
    (fun obs res => filterResult l z pr reg lg rg lc rc wl wr res obs)

theorem run_eq (w : World) :
    (OracleProgram.run (verifier l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr) (WhirSharedMachine.shared w)).run =
      (result l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr w,
        (history (step k) q (prog l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr) w).2) :=
  WhirLookupRegistration.monitored _ _ _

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
  obtain ⟨exc,sz,sound⟩ := localBound l z pow18 pr q fuel attempts mode reg ctx lg rg x y lc rc wl wr hq hn hl hr fl fr
  intro run
  refine ⟨exc,sz,?_⟩
  intro w out a p o ok
  rw [run_eq] at ok
  exact sound w out a p o ok

end
end FormalProof4FHE.HasteBoots.WhirLoggedAudit
