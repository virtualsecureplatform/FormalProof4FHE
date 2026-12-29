module
public import FormalProof4FHE.HasteBoots.HayatePublicTrace
public import FormalProof4FHE.HasteBoots.HayateQueryEvents

@[expose] public section
/-!
# Exact accounting for the two phases of a public verifier

A bound on accepting runs can be checked on the proof driver
alone by charging the fixed setup cost once. Its decision can
depend on the stored setup as well as on the proof state.
-/
namespace FormalProof4FHE.HasteBoots.HayateCallBudget

open InputIndexedOracle (World)
open HayateStatementWords (Key)
open HayatePreprocess (cost prepare Setup)
open HayatePublicStart (verifier start run)
open HayateProfileBytes (app)
open HayateCommands (Driver)
open HayateCommandRun (begin)
open HayateQueryEvents (Within)
open HayateQueryLog (count)
open HayateReference (finish)
open HayatePreprocessed (State)
open HayateArchive (book)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 23500

variable {S Z : Type} (m : ℕ) (p : Protocol16BlowupProfile) (pk : Key)
    (d : Setup → Driver S) (w : World) (s : S) (steps : ℕ) (limit : 1830 ≤ m)

local notation "hdr" => HayatePublicStart.id p w
local notation "proof" => HayateCommands.verifier m (d (prepare p pk w))
local notation "root" => verifier m p d
local notation "beginAt" => begin app (hdr,s)
local notation "setup" => prepare p pk w

include limit in
theorem total :
    count root w (start p pk s) (cost p + steps) =
      cost p + count proof w beginAt steps := by
  change (run m p pk d w s steps).2.length = _
  rw [HayatePublicTrace.split m p pk d w s steps limit,List.length_append,
    HayatePublicTrace.count m p pk d w s limit]
  rfl

include limit in
theorem accepts (verify : State S → Prop) :
    finish verify (HayateXofReader.run root w (start p pk s) (cost p + steps)) ↔
      finish (fun z => verify (.pure setup,z)) (HayateXofReader.run proof w beginAt steps) := by
  rw [← HayateArchive.value]
  change finish verify (run m p pk d w s steps).1 ↔ _
  rw [HayatePublicStart.equal m p pk d w s steps limit,
    HayatePreprocessed.run_eq p pk d m w (hdr,s) steps limit]
  rcases HayateXofReader.run proof w beginAt steps with _|(_|_) <;> rfl

variable (init : Z → S) (verify : State S → Prop) (bound : ℕ)

include limit in
theorem iff :
    Within root (cost p + steps) bound (start p pk ∘ init) (finish verify) ↔
    ∀ world z,
      let data := prepare p pk world
      let reader := HayateCommands.verifier m (d data)
      let st := begin app (HayatePublicStart.id p world,init z)
      finish (fun x => verify (.pure data,x)) (HayateXofReader.run reader world st steps) →
        cost p + count reader world st steps ≤ bound := by
  unfold Within
  refine forall_congr' fun world => forall_congr' fun z => ?_
  dsimp only [Function.comp_apply]
  rw [accepts m p pk d world (init z) steps limit,
    total m p pk d world (init z) steps limit]

theorem ofSteps (cap : cost p + steps ≤ bound) :
    Within root (cost p + steps) bound (start p pk ∘ init) (finish verify) :=
  fun _ _ _ => le_trans (HayateQueryLog.bound ..) cap

end
end FormalProof4FHE.HasteBoots.HayateCallBudget
