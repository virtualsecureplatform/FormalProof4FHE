module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkFirst

@[expose] public section
/-! The prelude reaches the first main draw without exposing trial keys. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkGate
open WhirHonestWorkFirst (Reaches head skip reject)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamProfile (Profile Choice)
open WhirHonestStreamDesign (Request)
open WhirHonestParentCase (decode)
open WhirHonestParentChecked (initial)
open WhirHonestWorkLimit (written)
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestWorkLookup (Written lookup receipts)
open WhirHonestWorkVerifier (log)
open WhirHonestNonceScope (seq blank)
open WhirLookupRegistration (Setup Prelude rawBefore before)
open WhirForkExecution (Check next)
open WhirAuxFork (Parent)
open WhirWirePrelude (extend)
open WhirLogSelection (Case)
open WhirHonestParentChecked (staged)
open WhirHonestAdaptiveWire (wire)
open WhirHonestParentChoice (boot)
open WhirTableInput (groups payload)
open scoped Classical
noncomputable section
variable {s z : Setup} {i k : ℕ} (w : World) (t : ℕ)

private theorem pureNext {A B : Type} (x : A) (f : A → Check B) :
    next (.pure (some x)) f = f x := rfl

theorem raw (pr : Digest) (fuel attempts : ℕ) (mode : Prelude s z i k)
    (check : Parent → Check Unit) (h : Written mode)
    (limit : ∀ a, Reaches w t (check a)) :
    Reaches w t (rawBefore pr fuel attempts s z (extend mode check)) := by
  obtain ⟨st,a,b,ha,hb,init,second,last⟩ := h
  simp only [rawBefore,extend,init,pureNext,second]
  apply skip w t (lookup _ _ _ _ _ ha)
  intro x _
  apply skip w t (lookup _ _ _ _ _ hb)
  intro y _
  apply head
  apply skip w t (last x y)
  intro _ _
  exact head w t (limit _)

theorem monitored {A : Type} {p : Check A} (test : List Observation → Prop)
    (h : Reaches w t p) :
    Reaches w t (WhirLookupRegistration.monitor p (fun l a => if test l then a else none)) := by
  intro a ha
  unfold log
  unfold value at ha
  rw [WhirLookupRegistration.monitored] at ha ⊢
  dsimp only at ha ⊢
  split at ha
  · exact h a ha
  · cases ha

set_option maxHeartbeats 1000000 in
theorem main (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr) (h : Written c.mode) :
    Reaches w t (boot c.d (wire c hl hr)) := by
  let _ := c.nz
  let check := WhirWireAudit.checks c.l c.z c.pow18 c.d c.budget c.fuel c.reg
    (groups c.left c.rl hl) (groups c.right c.rr hr) c.x c.y c.lc c.rc
    (payload c.left c.rl hl) (payload c.right c.rr hr)
  have bound (a : Parent) : Reaches w t (check a) := by
    unfold check WhirWireAudit.checks
    exact head w t (WhirHonestWorkFirst.total _ _ _ _ _ _ _ _ _ _ _)
  unfold boot WhirMultiplicity.prepare
  apply head
  change Reaches w t (before c.d c.fuel c.attempts c.br c.ks (wire c hl hr).mode)
  unfold before
  split
  · exact raw w t _ _ _ c.mode check h bound
  · apply monitored
    exact raw w t _ _ _ c.mode check h bound

variable (r : Profile) (fuel : ℕ) (a : Request)

theorem decoded (c : WhirLogSelection.Case) (h : Written c.mode)
    (s : Choice r) (ok : decode r c = some s) :
    Reaches w t (boot r.d s) := by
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

theorem first : Reaches w t (initial r fuel a) := by
  unfold initial
  split
  · apply skip w t (WhirHonestNonceScope.trials (WhirHonestStreamDesign.guarded a))
    intro f hit
    split
    · rename_i s ok
      split
      · exact decoded w t r _ (written w a f hit) s ok
      · exact reject w t
    · exact reject w t
  · exact reject w t

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkGate
