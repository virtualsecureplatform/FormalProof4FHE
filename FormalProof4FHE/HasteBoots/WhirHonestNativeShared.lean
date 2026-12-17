module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeJoint
public import FormalProof4FHE.HasteBoots.WhirHonestNativeExposure
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSelectCost

@[expose] public section
/-! The initial sample, header emission and the selected stage sampler
use one world. Only the fixed initial recipe needs a sampling estimate. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeShared
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage seed)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeRecord (start)
open WhirHonestFourRoots (Roots)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open OracleProgram (Program)

open MeasureTheory
open WhirHonestNativeSelect (select emitted)
open WhirHonestNativeExposure (follow included)
open WhirHonestNativeHeaders (prepare)
open WhirHonestCompleteClear (Safe risk)
open WhirHonestCompleteFinal (logOf)
open WhirHonestCompleteCollect (base sampled)
open WhirHonestCompleteCoverage (branch collect)
open WhirHonestNativeSample (publicPlan)
open WhirHonestNativeRun (calibrated)
open WhirHonestLayout (standalone)
open WhirHonestQueryBounds (sampling)
open WhirHonestNativeJoint (prepared after)
open WhirHonestNativeDispatch (fill)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
local notation "B" => build c d e l r a first second
local notation "Q" => setup t x y B
local notation "yes" => ready t x y B

local notation "S" => select t x y c d e l r a first second
local notation "P" => publicPlan Q yes t x y
def stages := follow S (fun i => setup t x y (withHeads c d e l r a first second i))
    (fun i => ready t x y (withHeads c d e l r a first second i))
local notation "path" => stages t x y c d e l r a first second

def chosen (w : World) := withHeads c d e l r a first second (value S w)
variable (w : World)
local notation "U" => chosen t x y c d e l r a first second w
local notation "T" => setup t x y U
local notation "good" => ready t x y U

theorem resample (hit : sampled Q yes w) (safe : Safe c.profile 9 w (logOf path w)) :
    sampled T good w := by
  have done := branch Q yes w WhirHonestRecipeSelection.single hit
  rw [← WhirHonestNativeInitial.same t x y c d e l r a first second (value S w) w] at done
  exact collect T good w (settings t x y U).first (show 0 < 9 by decide) done _ safe
    (included S (fun i => setup t x y (withHeads c d e l r a first second i))
    (fun i => ready t x y (withHeads c d e l r a first second i)) w
      ((WhirHonestNativeSelectCost.total t x y c d e l r a first second w).trans (by decide))
      (WhirHonestNativeSeed.shape t x y U))

structure Success : Prop where
  header : value (prepare c d e l r a first second (value (start T good) w)) w = some U
  sample : sampled T good w
  all : ∀ (h : Header) (g : Wire (U).c.k), prepared (fill T h g) good w

theorem successful (hit : sampled Q yes w) (safe : Safe c.profile 9 w (logOf path w)) :
    Success t x y c d e l r a first second w := by
  have h := resample t x y c d e l r a first second w hit safe
  exact ⟨emitted t x y c d e l r a first second w hit,h,after T good w (settings t x y U) h⟩

private theorem combine (f g h : World → Prop) (i j : ENNReal)
    (left : law {u | ¬ f u} ≤ i) (right : law {u | ¬ g u} ≤ j)
    (both : ∀ u, g u → f u → h u) : law {u | ¬ h u} ≤ i + j := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add left right))
  intro u bad
  by_contra fail
  exact bad (both u (Classical.byContradiction fun h => fail (.inr h))
    (Classical.byContradiction fun h => fail (.inl h)))

private theorem clear {A : Type} (pr : NativeRootMessage.Digest) (q : Program A) :
    law {u | ¬ Safe pr 9 u (logOf q u)} ≤ risk 9 (2^46) :=
  WhirHonestCompleteClear.bound pr 9 OracleProgramMachine.step q (2^46)

set_option maxRecDepth 4096 in
theorem raw :
    law {u | ¬ Success t x y c d e l r a first second u} ≤
      risk 9 (2^46) + sampling (base Q yes) (Q).layout := by
  exact combine (fun u => Safe c.profile 9 u (logOf path u)) (sampled Q yes)
    (Success t x y c d e l r a first second) _ _
    (clear c.profile path)
    (WhirHonestCompleteJoint.sample P Q yes standalone (calibrated t x y B))
    (successful t x y c d e l r a first second)

theorem bound :
    law {u | ¬ Success t x y c d e l r a first second u} ≤ 1 / 2^128 :=
  (raw t x y c d e l r a first second).trans
    ((add_le_add le_self_add le_self_add).trans
      (WhirHonestCompleteBundle.numeric P Q yes standalone (calibrated t x y B)))

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeShared
