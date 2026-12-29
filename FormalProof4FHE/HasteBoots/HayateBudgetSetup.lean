module
public import FormalProof4FHE.HasteBoots.HayateSetupReplay
public import FormalProof4FHE.HasteBoots.HayateBudgetEvents

@[expose] public section
/-!
# Allocation for reordered setup and repeated parameter calls

Setup replay permits more than eight parameter calls, or fewer
if the proof pass also supplies the missing entries. The test
charges the larger of the observed and modeled totals. Its
reserve is independent of the proof pass.
-/
namespace FormalProof4FHE.HasteBoots.HayateBudgetSetup

open InputIndexedOracle (World)
open NativeTranscript (Observation)
open HayateKeyLevels (Schedule)
open HayatePreprocess (cost)
open HayateStatementWords (Key)
open HayateSetupReplay (Matches)
open HayateMeterBook (Log)
open HayateBudgetEvents (enforce)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)

noncomputable section

def reserve (parameters : ℕ) := parameters - 8

theorem observed :
    reserve 11 = 3 ∧
    cost .b2_unitCol + reserve 11 = 1056806 ∧
    cost .b4_unitCol + reserve 11 = 2113574 ∧
    cost .b8_unitCol + reserve 11 = 4227110 := by decide +kernel

variable {m : ℕ} {S : Type} (w : World) (p : Protocol16BlowupProfile)
    (pk : Key) (s : Schedule) (is : List (Fin 8)) (history : List Observation)
    (h : Matches w p pk s is history)

include h

theorem charge (proof : ℕ) :
    cost p + reserve is.length + proof = history.length + (8 - is.length) + proof ∧
    cost p + reserve is.length + proof = max (history.length + proof) (cost p + proof) := by
  rw [HayateSetupReplay.budget w p pk s is history proof h,
    HayateSetupReplay.counted w p pk s is history h,cost,reserve]
  omega

theorem checked (test : Log m S → Prop) (z : Log m S) :
    enforce p (reserve is.length) test z ↔
      history.length + z.2.length ≤ 2^40 ∧ cost p + z.2.length ≤ 2^40 ∧ test z := by
  rw [enforce,(charge w p pk s is history h z.2.length).2,max_le_iff,and_assoc]

end
end FormalProof4FHE.HasteBoots.HayateBudgetSetup
