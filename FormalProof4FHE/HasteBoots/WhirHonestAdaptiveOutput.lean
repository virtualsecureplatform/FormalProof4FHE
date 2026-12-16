module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveReceipts

@[expose] public section
/-! The compiled PBS result follows from the circuit part of the joint
report. It does not require the two additional table measurement claims. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveOutput
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirLiftTerminal (jobs)
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptivePBS (verified)
open WhirLiftFreeze (Source)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirPbsRelation (Claim Registered result)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirHonestQueryState (State collectState finish preflight)
open WhirHonestAdaptiveWire (select pick)
open WhirHonestQuerySchedule (Job)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestRecipeSelection (FirstOnly)
noncomputable section

variable {br ks : Setup} {index n m k gl gr rl rr h t b f : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)

def RegisteredAt (s : Selection br ks index n m k) (x : Claim) :=
  ∀ a, Registered (WhirMultiplicity.circuit (registered (design (jobs s.stages)) a)) x

theorem output {left : Source br gl rl h t b f} {right : Source ks gr rr h t b f}
    (x : Claim) (reg : ∀ st, RegisteredAt (choose st) x)
    (w : World) (ok : verified pow18 pr ctx q pre choose left right w)
    (v : WhirForkVerifier.Result k)
    (hit : (history (step k) q (program pow18 pr ctx q pre choose) w).1 = .inr (some v)) :
    x.output = result x := by
  obtain ⟨a,p,o⟩ := v
  obtain ⟨⟨_,_,_,_,e,_,_,zero,gates,_⟩,_⟩ := ok a p o hit
  exact WhirPbsRelation.correct (a := e.base 0) (g := e.base 3) ⟨zero,gates⟩ (reg (answer pre w) a)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

private theorem placed (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :
    let _ := u.base.nz
    RegisteredAt (pick u posL posR z rs) u.claim := by
  intro inst a
  exact WhirPbsCase.registered (WhirPbsAssignment.request (assignment (finish u z rs))) a

theorem installed (st : State) :
    let _ := u.base.nz
    RegisteredAt (select u recipes space fields posL posR st) u.claim :=
  placed u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2

def run :=
  let _ := u.base.nz
  program u.base.pow18 u.base.d u.base.ctx u.base.budget (collectState u recipes space aux l fields)
    (select u recipes space fields posL posR)

def wrong : Set World := {w | u.claim.output ≠ result u.claim ∧
  ∃ v, (history (step u.base.k) u.base.budget
    (run u recipes space aux l fields posL posR) w).1 = .inr (some v)}

theorem risk (first : FirstOnly l) (guard : preflight u.base = true) :
    law (wrong u recipes space aux l fields posL posR) +
      (u.base.budget : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 := by
  let _ := u.base.nz
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveReceipts.bounded u recipes space aux l fields posL posR first guard
  refine (add_le_add (measure_mono ?_) le_rfl).trans se
  rintro w ⟨ne,v,hit⟩
  by_contra outside
  exact ne (output u.base.pow18 u.base.d u.base.ctx u.base.budget
    (collectState u recipes space aux l fields) (select u recipes space fields posL posR)
    u.claim (installed u recipes space fields posL posR) w (he w outside) v hit)

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveOutput
