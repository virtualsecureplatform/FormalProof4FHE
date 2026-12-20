module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveChoose

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSubmit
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
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable (t : Trusted) (x y : Ciphertext 728) (u : Recipe)
    (h : Header) (v : ℕ → K)

open WhirHonestNativeMaskSend (submit)
open WhirNativeFractionObserveChoose (choice)

local notation "R" => setup t x y u
local notation "ok" => ready t x y u
local notation "F" => fixed (base R ok)

/-- Requests bundle a type of advice. Stability here requires no
measurable space or countability on that larger universe. -/
def FixedRequest (f : World → Option Request) : Prop :=
  ∀ w, ∀ᶠ q in 𝓝 w, f q = f w

theorem FixedRequest.bind {f : World → Option Request} (hf : FixedRequest f)
    {g : Option Request → World → A} (hg : ∀ r, Stable (g r)) :
    Stable (fun w => g (f w) w) := by
  intro w
  filter_upwards [hf w,hg (f w) w] with q eq other
  exact (congrArg (fun r => g r q) eq).trans other

set_option maxRecDepth 4096 in
theorem submission : FixedRequest (fun w => submit t x y u w h v) := by
  have jobs := choice F (plans (base R ok)) (space (base R ok)) (R).advice.aux (R).layout (R).fields
  have bodies := jobs.bind (g := fun j w => proof w F j (rows u.c) (R).layout h v)
    (fun j => WhirNativeFractionObserveIssue.issued F j (rows u.c) (R).layout h v)
  intro w
  filter_upwards [bodies w] with q eq
  exact congrArg (Option.map (fill R h)) eq

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSubmit
