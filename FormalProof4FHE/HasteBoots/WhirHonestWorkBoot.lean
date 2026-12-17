module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkLookup

@[expose] public section
/-! Charge the two main openings after replaying the selected lookup prelude. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkBoot
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestWorkLookup (Written lookup receipts)
open WhirHonestWorkMain (Trials zero combine price total)
open WhirHonestWorkVerifier (log)
open WhirHonestWorkResponse (preserve)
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
noncomputable section
variable {s z : Setup} {i k : ℕ} (w : World) (t : ℕ)

theorem stagedWritten (c : Case) (h : Written c.mode) : Written (staged c).mode := by
  obtain ⟨st,a,b,ha,hb,init,second,last⟩ := h
  refine ⟨st,a,b,ha,hb,init,second,?_⟩
  intro x y
  exact seq (last x y) fun _ => seq (receipts c _) fun _ => blank _

theorem skip {A B : Type} {p : Check A} {f : A → Check B} {n : ℕ}
    (h : WhirHonestNonceScope.Separated p) (rest : ∀ a, Trials w t (f a) n) :
    Trials w t (next p f) n := by
  simpa only [Nat.zero_add] using combine w t (zero w t h) rest

private theorem pureNext {A B : Type} (x : A) (f : A → Check B) :
    next (.pure (some x)) f = f x := rfl

theorem raw (pr : Digest) (fuel attempts : ℕ) (mode : Prelude s z i k)
    (check : Parent → Check Unit) (n : ℕ) (h : Written mode)
    (limit : ∀ a, Trials w t (check a) n) :
    Trials w t (rawBefore pr fuel attempts s z (extend mode check)) n := by
  obtain ⟨st,a,b,ha,hb,init,second,last⟩ := h
  simp only [rawBefore,extend,init,pureNext,second]
  apply skip w t (lookup _ _ _ _ _ ha)
  intro x
  apply skip w t (lookup _ _ _ _ _ hb)
  intro y
  apply preserve w t
  · exact skip w t (last x y) fun _ => preserve w t (limit _) fun _ => blank _
  · exact fun _ => blank _

theorem monitored {A B : Type} {p : OracleProgram.Program A} {n : ℕ}
    (f : List Observation → A → B) (h : Trials w t p n) :
    Trials w t (WhirLookupRegistration.monitor p f) n := by
  unfold Trials log
  rw [WhirLookupRegistration.monitored]
  exact h

set_option maxHeartbeats 1000000 in
theorem main (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr) (h : Written c.mode) :
    Trials w t (boot c.d (wire c hl hr)) (price c.fuel + price c.fuel) := by
  let _ := c.nz
  let check := WhirWireAudit.checks c.l c.z c.pow18 c.d c.budget c.fuel c.reg
    (groups c.left c.rl hl) (groups c.right c.rr hr) c.x c.y c.lc c.rc
    (payload c.left c.rl hl) (payload c.right c.rr hr)
  have bound (a : Parent) : Trials w t (check a) (price c.fuel + price c.fuel) := by
    unfold check WhirWireAudit.checks
    apply combine w t (total _ _ _ _ _ _ _ _ _ _ _)
    exact fun _ => total _ _ _ _ _ _ _ _ _ _ _
  unfold boot WhirMultiplicity.prepare
  apply preserve w t
  · change Trials w t (before c.d c.fuel c.attempts c.br c.ks (wire c hl hr).mode) _
    unfold before
    split
    · exact raw w t _ _ _ c.mode check _ h bound
    · apply monitored
      exact raw w t _ _ _ c.mode check _ h bound
  · exact fun _ => blank _

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkBoot
