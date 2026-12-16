module
public import FormalProof4FHE.HasteBoots.WhirHonestWirePrefix

@[expose] public section
/-! Carry raw acceptance through the new history index. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireLift
open WhirHonestWirePrefix (move decoded)
open WhirHonestOuterRun (raw)
open WhirHonestAdaptivePlan (value)
open WhirHonestQueryRule (verify erase)
open WhirHonestQueryState (decode preflight)
open WhirHonestWireIndex (room changeFixed changeCase)
open WhirHonestQuerySchedule (Job)
open WhirHonestDenominatorPair (Pair)
open WhirHonestQueryState (finish State)
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
noncomputable section

variable (q : ℕ)
variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

open WhirHonestWirePrefix (repack sameLocation)
open WhirHonestAdaptivePlan (Packet)
open WhirHonestQuerySelector (writeRoots)

open WhirHonestAdaptiveRisk (placed)

def make (p : Packet u) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (x : {x // Within u p.root x}) : Case :=
  let f := WhirHonestRegistryPlacement.install u p.root x.1 x.2
  let roots : Roots := fun i => (rs i).2
  compiled {f with base := {f.base with mode := WhirHonestCommitPlan.write u.base.d u.base.fuel u.aux p.plan p.header roots}}

theorem made (p : Packet u) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :
    compiled (writeRoots u p rs) = make u p rs (placed u p) := by rfl

theorem assigned (p : Packet u) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :
    compiled (writeRoots (changeFixed q u) (repack q u p) rs) =
      changeCase q (compiled (writeRoots u p rs)) := by
  rw [made,made,sameLocation]
  rfl

theorem compiledAt (a : Job u) (w : World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :
    compiled (finish (changeFixed q u) (move q u a,w) rs) =
      changeCase q (compiled (finish u (a,w) rs)) :=
  assigned q (WhirHonestQueryState.base u (a,w)) (WhirHonestQueryState.packet u (a,w)) rs

theorem decodedAt (st : State) :
    compiled (decode (changeFixed q u) recipes (room q u recipes space) fields st) =
      changeCase q (compiled (decode u recipes space fields st)) := by
  unfold decode
  erw [decoded q u recipes space fields]
  exact compiledAt q u _ _ _

theorem guarded (small : q ≤ 2^46) (size : q * u.base.n ≤ 2^140)
    (ok : preflight u.base = true) :
    preflight (changeFixed q u).base = true := by
  have h := ((WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp ok).2.2
  exact (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d q u.base.n).mpr ⟨small,size,h⟩

def Passed (c : Case) (w : World) := value (raw c) w ≠ none

theorem inner (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (w : World) (ok : value (verify u z rs) w ≠ none) :
    Passed (compiled (finish u z rs)) w := by
  unfold verify value at ok
  rw [WhirLookupRegistration.monitored] at ok
  intro h
  apply ok
  change erase (value (raw (compiled (finish u z rs))) w) = none
  rw [h]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestWireLift
