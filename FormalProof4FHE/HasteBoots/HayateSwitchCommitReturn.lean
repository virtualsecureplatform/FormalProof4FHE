module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitPass

@[expose] public section
/-! Run the extracted level loop from entry through the drop edge
and observe the entire updated buffer at its return. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Walk
open Layout

def args (d : ℕ) : List V := [Code.borrow p,.word d,label]
def run (w : Writer) (d : ℕ) (v : V) : Option V :=
  (Code.mutate (vm w) p (1 + 7*d + 2) (args d) v ()).map (·.2.1)

theorem enter (w : Writer) (d : ℕ) (f : Store) :
    (head d d f).has (Code.invoke (vm w) p 1
      (Code.external p (args d) (.vector (slots d) f)) ()) := by
  unfold head
  rw [Layout.start]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem leave (w : Writer) (d : ℕ) (g b : Store) :
    (Code.observe (vm w) p ((vm w).run p ((head d 0 g).start b) 2)).map (·.2.1) =
      some (.vector (slots d) g) := by rfl

theorem run_eq {w : Writer} {d n : ℕ} {H : Hash} {c : ℕ → Column n} {f : Store}
    (spec : Correct w H) (ok : Layout.Holds H c d d f) (hi : d < 32) :
    ∃ g, run w d (.vector (slots d) f) = some (.vector (slots d) g) ∧
      Layout.Holds H c d 0 g := by
  obtain ⟨g,path,final⟩ := loop spec ok le_rfl hi
  obtain ⟨b,hb⟩ := Entry.restart (enter w d f)
  have step : (head d 0 g).has (Code.invoke (vm w) p (1+7*d)
      (Code.external p (args d) (.vector (slots d) f)) ()) := by
    rw [Code.invoke_add,hb]
    exact path b
  obtain ⟨m,hm⟩ := Entry.restart step
  refine ⟨g,?_,final⟩
  rw [run,Code.mutate,Code.invoke_add _ _ (1+7*d) 2,hm]
  exact leave _ _ _ _

end Walk

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
