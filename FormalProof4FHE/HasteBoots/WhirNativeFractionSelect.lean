module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionHeads

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSelect

open InputIndexedOracle (Input World)
open WhirHonestNativeStage (Stage seed)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeSeed (setup ready)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeRecord (start issue codec pack)
open WhirHonestFourRoots (Roots)
open WhirHonestNativeInitial (guarded)
open WhirHonestNativeSelect (choose select)
open WhirHonestNativeHeaders (captured)
open WhirHonestNativeReplies (replies)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestLoop (Run)
open WhirLookupRegistration (monitored)
open WhirHonestPhaseReplay (Log)
open WhirHonestNativeAllocation (equations gates)
open WhirGkrLayout (Chain)
open WhirDeltaExecution (Built)
open WhirSharedMachine (shared)
open WhirNativeFractionIssue (current)
open WhirNativeFractionIssued (positions exactRecord)
noncomputable section
variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory) (rs : Roots) (w : World)
    {u : Chain (br b) equations gates} {v : Chain (ks z) equations gates} {o p : Built} {obs : Log}
local notation "V" => build c d e l r a first second
local notation "S" => select t x y c d e l r a first second
local notation "P" => start (setup t x y V) (ready t x y V)
local notation "Guard" => guarded V rs
local notation "T" => ((u,o),(v,p))

theorem selected (issued : value P w = rs) (hit : Run w Guard T obs) :
    value S w = captured c d e l r a first second rs u v obs := by
  rw [select,WhirHonestAdaptivePlan.result,issued]
  unfold value choose
  rw [monitored,hit]
  rfl

variable (bs : Input × Input)
local notation "U" => withHeads c d e l r a first second bs
local notation "R" => setup t x y U
local notation "Y" => ready t x y U

theorem repeated (hit : Run w Guard T obs) : Run w (guarded U rs) T obs := by
  rw [WhirHonestNativeInitial.check]
  exact hit

theorem recorded (issued : value P w = rs) (hit : Run w Guard T obs) :
    ∃ hp, value (issue R Y) w = codec.encode (pack rs) ++ replies Guard (shared w) ++
        replies (current U T hp) (shared w) ∧
      cost (issue R Y) w = cost P w + cost Guard w + cost (current U T hp) w := by
  have same := WhirHonestNativeInitial.roots t x y c d e l r a first second bs
  have good := repeated c d e l r a first second rs w bs hit
  have startEq : value (start R Y) w = rs := by rw [same,issued]
  have hp := positions U rs T good
  have result := exactRecord t x y U rs T startEq good hp
  rw [same,WhirHonestNativeInitial.check] at result
  exact ⟨hp,result⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSelect
