module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkBoot

@[expose] public section
/-! Bound every verifier execution, including rejected requests. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkLimit
open InputIndexedOracle NativeTranscript
open WhirHonestWorkMain (Trials zero length price)
open WhirHonestWorkLookup (Written writer)
open WhirHonestWorkBoot (main stagedWritten)
open WhirHonestWorkResponse (following)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamProfile (Profile Choice)
open WhirHonestStreamDesign (Request prepare)
open WhirHonestParentCase (decode)
open WhirHonestParentChoice (boot)
open WhirHonestParentChecked (initial finish verify staged)
open WhirHonestCompleteTail (budget)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySelector (writeRoots)
open WhirHonestNonceScope (trials)
open NativeBabyBearLookupLogBudget (Entries)
noncomputable section

variable (w : World) (t : ℕ) (r : Profile) (parse : Input → Option WhirPbsCase.Request)
    (fuel : ℕ) (a : Request)

theorem roots (u : Fixed) (p : WhirHonestAdaptivePlan.Packet u)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :
    Written (compiled (writeRoots u p rs)).mode :=
  writer u.base.d u.base.fuel u.aux p.plan p.header (fun i => (rs i).2)

theorem written (f : Fixed) (hit : value (prepare a) w = some f) :
    Written (staged (compiled f)).mode := by
  apply stagedWritten
  unfold prepare WhirHonestGateVerifier.guard at hit
  split at hit
  · rw [result] at hit
    obtain rfl := Option.some.inj hit
    unfold WhirHonestStreamDesign.finish WhirHonestQueryState.decode WhirHonestQueryState.finish
    exact roots _ _ _
  · cases hit

theorem decoded (c : WhirLogSelection.Case) (h : Written c.mode)
    (s : Choice r) (ok : decode r c = some s) :
    Trials w t (boot r.d s) (price s.fuel + price s.fuel) := by
  unfold decode at ok
  split at ok
  · rename_i eq
    subst r
    split at ok
    · split at ok
      · cases ok
        exact main _ _ _ _ _ h
      · cases ok
    · cases ok
  · cases ok

theorem first : Trials w t (initial r fuel a) (price fuel + price fuel) := by
  unfold initial
  split
  · have clean := zero w t (trials (WhirHonestStreamDesign.guarded a))
    rw [← Nat.zero_add (price fuel + price fuel)]
    apply following w t clean
    intro f hit
    split
    · rename_i s ok
      split
      · rename_i eq
        rw [← eq]
        exact decoded w t r _ (written w a f hit) s ok
      · exact length w t (Entries.pure _ _ _)
    · exact length w t (Entries.pure _ _ _)
  · exact length w t (Entries.pure _ _ _)

theorem second (x : Option (WhirAuxFork.Parent × WhirForkVerifier.Wire r.k)) :
    Trials w t (finish r parse fuel a x) (11 + budget fuel) := by
  let _ := r.nz
  rcases x with _|⟨b,v⟩
  · exact length w t (Entries.pure _ _ _)
  rw [finish]
  split
  · exact length w t (Entries.pure _ _ _)
  · split
    · exact WhirHonestWorkResponse.total _ _ _ _ _ _ _ _
    · exact length w t (Entries.pure _ _ _)

theorem full : Trials w t (verify r parse fuel a)
    (price fuel + price fuel + (11 + budget fuel)) := by
  unfold verify Trials
  rw [WhirHonestWorkVerifier.append]
  exact (WhirHonestWorkVerifier.add _ _ _).trans
    (Nat.add_le_add (first w t r fuel a) (second w t r parse fuel a _))

theorem nine : WhirHonestWorkVerifier.Limited r parse 9 w a 17470 := by
  intro i _
  refine Nat.le_trans (full w i r parse 9 a) ?_
  rw [WhirHonestWorkResponse.nine]
  exact Nat.add_le_add (Nat.add_le_add WhirHonestWorkMain.nine WhirHonestWorkMain.nine) le_rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkLimit
