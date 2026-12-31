module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceEntry

@[expose] public section
/-! Fix the opening branch using the inner tag of the projected geometry, and split each accepted role at the comparison and opening calls. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain
open HayateRustEntry HayateRustAccepted
open HayateRustDeferred (path)
open HayateRustRoles (singleGate handoffId keyId keySlot mainSlot)
open HayateRustVerifiers (role params setup packet gates opening comparisons head beforeOpening
  finish offset configId countId compareId checkId openId program Present from_path)

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {s : Surface} {x y z : S}

theorem active {i : ℕ} (trace : Record library m i a r t) :
    Accepts (library i).code t :=
  accepts_widen (g := (library i).active m a r) (fun _ h => (List.mem_filter.mp h).1) trace.control

/-- Test the actual geometry beneath the projected parameter object. -/
def lifted (params : Value α) := ((params.get 0).get 7).tag = 1

abbrev At (m : Model α) (fx : Effects α S) (b : Bool) (k : Entry) (a : Call α)
    (r : Local α) (t : List (Event (Call α))) := Child library m fx (role b k) a r t
theorem role_path (cfg : b = true → lifted ((params b a).get 0))
    (h : Run library m fx (.body (role b k)) a x y) :
    ∃ r t, Record library m (role b k) a r t ∧ Chain (At m fx b k a r t) (program b k) x y := by
  obtain ⟨r,t,rec',seq⟩ := decompose h
  refine ⟨r,t,rec',seq _ ?_⟩
  cases b
  · cases k
    · exact key.routed (active rec')
    · exact keyBatch.routed (active rec')
    · exact keyBatch.routed (active rec')
  have config : ((((a.arg 0).get 0).get 0).get 7).tag = 1 := cfg rfl
  cases k
  · apply direct.routed
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ rec'.control
    intro g _ ok
    unfold direct.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl
  · apply fused.routed
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ rec'.control
    intro g _ ok
    unfold fused.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl
  · apply prefixed.routed
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ rec'.control
    intro g _ ok
    unfold prefixed.lifting
    split
    next eq => simpa only [eq,eval,config] using ok
    · rfl

def Route (m : Model α) (fx : Effects α S) (b : Bool) (k : Entry)
    (a : Call α) (r : Local α) (t : List (Event (Call α))) (x y : S) :=
  ∃ u v w z,
    Chain (At m fx b k a r t) (head b k) x u ∧
    At m fx b k a r t (compareId b k) u v ∧
    Chain (At m fx b k a r t) (beforeOpening b k) v w ∧
    At m fx b k a r t (openId b k) w z ∧
    Chain (At m fx b k a r t) (finish b k) z y

theorem route (cfg : b = true → lifted ((params b a).get 0))
    (h : Run library m fx (.body (role b k)) a x y) :
    ∃ r t, Record library m (role b k) a r t ∧ Route m fx b k a r t x y := by
  obtain ⟨r,t,tr,seq⟩ := role_path cfg h
  obtain ⟨u,pre,next⟩ := seq.split
  obtain ⟨v,call,next⟩ := next.next
  change Chain _ (beforeOpening b k ++ (path [openId b k] ++ finish b k)) v y at next
  obtain ⟨w,late,next⟩ := next.split
  obtain ⟨z,op,last⟩ := next.next
  exact ⟨r,t,tr,u,v,w,z,pre,call,late,op,last⟩

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
