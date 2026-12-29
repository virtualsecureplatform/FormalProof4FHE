module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Booleans
public import FormalProof4FHE.HasteBoots.HayateRustModelChange
public import FormalProof4FHE.HasteBoots.HayateRustPrepared

@[expose] public section
/-!
# Recovering actual predicate results at every reachable depth
-/
namespace FormalProof4FHE.HasteBoots.HayateRustReported

open HayateRustCalls HayateRustOperands HayateRustRun HayateRustBoolean
open HayateRustSource HayateRustExecution
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {fx : Effects α S}
    {x y : S} {fn : Target} {a : Call α} {cmp : HayateRustComparators.Operations α}
def Output (n : String) (c : Call α) :=
  ∀ b, required n = some b → c.out.tag = b.toNat

def reading (fx : Effects α S) : Effects α S where
  region f c x y ts := Output f.name c ∧ fx.region f c x y ts
  leaf n c x y := Output n c ∧ fx.leaf n c x y

theorem recorded (entry : Reports fn a)
    (h : Accepts cmp model fx fn a x y) : Accepts cmp model (reading fx) fn a x y := by
  obtain ⟨depth,h⟩ := h
  refine ⟨depth,?_⟩
  induction depth generalizing fn a x y with
  | zero => cases h
  | succ d ih =>
    cases fn with
    | foreign n => exact ⟨h.1,entry,h.2⟩
    | body i =>
      obtain ⟨done,u,ts,steps,region⟩ := h
      exact ⟨done,u,ts,path steps (fun pass run => ih pass run) (polarity_valid i),entry,region⟩

theorem prepared {s : HayateRustAccepted.Surface} {exampleCall : Bool}
    (h : Accepts cmp model fx (.body (HayateRustPrepared.entry s exampleCall)) a x y) :
    Accepts cmp model (reading fx) (.body (HayateRustPrepared.entry s exampleCall)) a x y := by
  apply recorded _ h
  intro b hb
  have none : expected (.body (HayateRustPrepared.entry s exampleCall)) = none := by
    cases s <;> cases exampleCall <;> decide +kernel
  rw [none] at hb
  contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustReported
