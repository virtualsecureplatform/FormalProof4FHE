module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskIssue

@[expose] public section
/-! Install the generated body in the same recorded request and prove checked acceptance. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSubmit
open InputIndexedOracle NativeTranscript
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeDispatch (fill)
open WhirHonestCompleteCollect (base chosen)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestNativeMaskIssue (available proof answered issued)
open WhirHonestNativeMaskBound (Linked)
open WhirHonestNativeMaskAccept (accept Answered)
open WhirHonestNativeSelection (edit)
open WhirHonestCompleteResponse (rows)
open WhirHonestHeader (Header)
open WhirHonestParentChecked (accepted)
open WhirHonestStreamProfile (profile)
open WhirGoldFour (K)
open WhirForkVerifier (Wire)
open WhirHonestStreamDesign (Request)
noncomputable section

theorem updated (w : World) (r : Request) (ok : r.table.ready = true)
    (first : WhirHonestRecipeSelection.FirstOnly r.layout) (h : Header)
    (f : Wire r.table.design.c.k) :
    chosen (fill r h f) ok w = edit (fixed (base r ok)) h f (chosen r ok w) :=
  WhirHonestNativeSelection.write (fixed (base r ok)) (plans (base r ok)) (space (base r ok))
    h f r.advice.aux r.layout r.fields w first

variable (t : Trusted) (x y : Ciphertext 728) (u : Recipe) (w : World)
    (h : Header) (v : ℕ → K)
local notation "R" => setup t x y u
local notation "ok" => ready t x y u
local notation "F" => fixed (base R ok)
local notation "J" => chosen R ok w

def ReadyAt := available w F J (rows u.c) (R).layout h
def generate : Option (Wire u.c.k) := proof w F J (rows u.c) (R).layout h v

theorem answeredAt (f : Wire u.c.k)
    (yes : answered w F (edit F h f J) (rows u.c) (R).layout f) :
    Answered w (fill R h f) f ok := by
  rw [← updated w R ok (settings t x y u).first h f] at yes
  exact yes

variable (parse : Input → Option WhirPbsCase.Request)

def Correct :=
  ∀ f, generate t x y u w h v = some f → accepted (profile u.c) parse u.c.fuel (fill R h f) w

theorem submit (links : ∀ f, Linked parse w (fill R h f) f)
    (pre : ReadyAt t x y u w h) : Correct t x y u w h v parse := by
  intro f gen
  have yes := issued w F J (rows u.c) (R).layout h v
    (WhirHonestRecipeSelection.early (settings t x y u).first) pre f gen
  exact accept parse w (fill R h f) f (links f) ok (answeredAt t x y u w h f yes)
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSubmit
