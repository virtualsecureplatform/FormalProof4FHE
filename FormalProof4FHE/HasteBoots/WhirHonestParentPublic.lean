module
public import FormalProof4FHE.HasteBoots.WhirHonestParentCase
import all FormalProof4FHE.HasteBoots.WhirHonestStreamCache

@[expose] public section
/-! One adaptive checked submission with unrestricted scalar, nonce and coset prequeries. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentPublic
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value cost charge result)
open WhirHonestStreamProfile (Choice profile Profile window)
open WhirHonestStreamDesign (Request prepare fits)
open WhirHonestStreamCache (packed)
open WhirHonestStreamSplitRequest (forged)
open WhirHonestParentCase (Rule checked decode cover)
open WhirHonestParentPrice (bound)
open WhirFixedAssignment (compiled)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request) (r : Profile) (u : Rule r)

def admissible (a : Request) (w : World) :=
  profile a.table.design.c = r ∧
    ∀ f, value (prepare a) w = some f → checked r u (compiled f) w

def violation : Set World := {w | cost p w ≤ 2^42 ∧
  admissible r u (route (value p w)) w ∧ w ∈ forged p route}

private def runner := OracleProgram.bind p fun x => packed (prepare (route x))

theorem sound : law (violation p route r u) ≤ 1 / 2^80 := by
  let _ := r.nz
  rcases Set.eq_empty_or_nonempty (violation p route r u) with empty|⟨v,_,⟨hv,av⟩,bad⟩
  · rw [empty,measure_empty]
    exact zero_le
  obtain ⟨t,ht,err⟩ := WhirHonestJointPublic.transfer p route v bad
  obtain ⟨fallback,_⟩ := cover r u (compiled t) ((fits _ v t ht err).1.trans hv) v err (av t ht)
  let choose := fun x => (Option.bind x fun f => decode r (compiled f)).getD fallback
  obtain ⟨e,se,he⟩ := WhirHonestParentChoice.simultaneous r.pow18 r.d u.pub u.fuel
    (runner p route) choose (window r.n) u.size
  refine (measure_mono ?_).trans se
  rintro w ⟨small,⟨eq,ok⟩,hit⟩
  by_contra out
  obtain ⟨f,hf,wrong⟩ := WhirHonestJointPublic.transfer p route w hit
  obtain ⟨same,le⟩ := fits _ w f hf wrong
  obtain ⟨s,a,hs,fuel,agree,short,yes,no⟩ :=
    cover r u (compiled f) (same.trans eq) w wrong (ok f hf)
  obtain ⟨replay,len⟩ := WhirHonestStreamCache.exactReplay _
    (WhirHonestStreamDesign.guarded (route (value p w))) w
  have selected : choose (value (runner p route) w) = s := by
    unfold runner
    rw [result,show value _ w = some f from replay.trans hf]
    change (decode r (compiled f)).getD fallback = s
    rw [hs]
    rfl
  have safe := he w out
  dsimp only at safe
  rw [selected] at safe
  apply no
  refine safe fuel ?_ a yes agree
  unfold runner
  rw [charge]
  refine (Nat.add_le_add (Nat.add_le_add small len) short).trans ?_
  unfold bound
  unfold WhirHonestStreamPrice.cap at le
  omega

end
end FormalProof4FHE.HasteBoots.WhirHonestParentPublic
