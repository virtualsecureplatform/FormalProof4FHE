module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeCaptured

@[expose] public section
/-! The selector records exactly the two prefixes of the sampled job.
Later header and wire writes preserve both receipts. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePrefixes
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

open WhirHonestNativeCaptured (Captured Written transport)
open WhirHonestNativeInitial (guarded check roots)
open WhirHonestNativeSelect (choose select)
open WhirHonestNativeHeaders (captured included)
open WhirHonestNativeShared (Success chosen)
open WhirHonestNativeDispatch (fill stable)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestLoop (Run)
open WhirLookupRegistration (monitored)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory) (bs : Input × Input)
local notation "V" => withHeads c d e l r a first second bs
local notation "B" => build c d e l r a first second
local notation "R" => setup t x y V
local notation "ok" => ready t x y V
local notation "Q" => setup t x y B
local notation "yes" => ready t x y B

local notation "C" => choose c d e l r a first second
local notation "S" => select t x y c d e l r a first second

open WhirHonestNativeAllocation (equations gates)
open WhirGkrLayout (Chain)
open WhirHonestPackageSampler (left right)
open WhirHonestChainWriter (write)
open WhirHonestNativeHeaders (updated)
open WhirHonestCompleteAnchor (Includes)
open WhirHonestCommitPlan (context)
local notation "fresh" => updated d e l r first second bs

private theorem receipt (rs : Roots) (w : World) (eq : bs = value (C rs) w)
    (bl : Chain (br b) equations gates) (dr : Chain (ks z) equations gates)
    (i j : WhirDeltaExecution.Built) (obs : List Observation)
    (run : Run w (guarded B rs) ((bl,i),(dr,j)) obs) :
    ∀ (p : WhirLookupRegistration.Branch (br b)) (q : WhirLookupRegistration.Branch (ks z)),
    p.parent = context c.fields rs c.fields.br (rs 1) →
    q.parent = context c.fields rs c.fields.ks (rs 2) →
    Includes c.profile 9 1 w p (write bl a (left fresh) (fresh).flags.left) (fresh).br.head ∧
    Includes c.profile 9 1 w q (write dr a (right fresh) (fresh).flags.right) (fresh).ks.head := by
  have same : bs = captured c d e l r a first second rs bl dr obs := by
    unfold Run at run
    rw [eq,value,choose,monitored]
    erw [run]
    rfl
  rw [same]
  exact included c d e l r a first second rs bl dr obs
    (plan d e).left (plan d e).right w i j run

theorem capture (rs : Roots) (w : World) (key : NativeRootMessage.Digest)
    (eq : bs = value (C rs) w) :
    Captured (fixed (base R ok)) (plans (base R ok) key) (V).fields rs w := by
  intro bl dr i j obs run
  change Run w (guarded V rs) ((bl,i),(dr,j)) obs at run
  rw [check] at run
  exact receipt c d e l r a first second bs rs w eq bl dr i j obs run

variable (w : World)
local notation "U" => chosen t x y c d e l r a first second w
local notation "T" => setup t x y U
local notation "good" => ready t x y U

theorem choice : value S w = value (C (value (start T good) w)) w := by
  unfold chosen
  rw [roots,select,WhirHonestAdaptivePlan.result]

theorem written (h : Success t x y c d e l r a first second w)
    (head : Header) (g : Wire (U).c.k) : Written (fill T head g) good w := by
  apply transport _ _ _ (stable T good head g (settings t x y U)) (h.all head g).1
  exact capture t x y c d e l r a first second (value S w) (value (start T good) w) w
    (WhirHonestCompleteIssue.job (fill T head g) good w).key
    (choice t x y c d e l r a first second w)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativePrefixes
