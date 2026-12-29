module
public import FormalProof4FHE.HasteBoots.HayateRebase
public import FormalProof4FHE.HasteBoots.HayatePublic

@[expose] public section
/-!
# All six native roles support changing the candidate list

Each interpretation preserves the early and late checks and the
public coefficient tests. The only change in the backend is the
opening paired with each normalized batch.
-/
namespace FormalProof4FHE.HasteBoots.HayateUpdates

open HayateNative (Batch)
open HayateRebase (pool backend Update)
open HayateErasedComponents (products equality zero pair array)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

variable {g : ℕ} (b : Batch)

def fused : Update (HayatePublic.fused (g := g) b) where
  put t a := ⟨pool t,a.shared,a.gates,backend t a.backend⟩
  maps _ _ _ _ _ ok := ok
  keeps t a := by
    refine ⟨products _ _ a.shared,rfl,?_,fun _ h => h,fun _ => rfl,
      fun _ _ h => h,fun _ _ _ _ h => h⟩
    intro _ _
    apply array
    intro i
    apply pair
    · exact equality _ _ _ _ _
    exact fun _ => zero _ _ _ _

def prefixed : Update (HayatePublic.prefixed (g := g) b) where
  put t a := ⟨pool t,a.shared,a.extra,backend t a.backend⟩
  maps _ _ _ _ _ ok := ok
  keeps t a := by
    refine ⟨products _ _ a.shared,rfl,?_,fun _ h => h,fun _ => rfl,
      fun _ _ h => h,fun _ _ _ _ h => h⟩
    intro _ _
    apply pair
    · exact zero _ _ _ _
    exact fun _ => equality _ _ _ _ _

def switching : Update (HayatePublic.switching (g := g) b) where
  put t a := ⟨pool t,a.input,a.shared,a.extracts,backend t a.backend⟩
  maps _ _ _ _ _ ok := ok
  keeps t a := by
    refine ⟨?_,rfl,?_,fun _ h => h,fun _ => rfl,fun _ _ h => h,fun _ _ _ _ h => h⟩
    · apply pair
      · apply array
        exact fun _ => equality _ _ _ _ _
      exact fun _ => products _ _ a.shared
    intro _ _
    apply array
    exact fun _ => zero _ _ _ _

def single16 : Update (HayatePublic.single16 (g := g)) where
  put t a := ⟨pool t,a.product,a.gate,backend t a.backend⟩
  maps _ _ _ _ _ ok := ok
  keeps t a := by
    refine ⟨?_,rfl,?_,fun _ h => h,fun _ => rfl,fun _ _ h => h,fun _ _ _ _ h => h⟩
    · exact zero _ _ _ _
    intro _ _
    apply pair
    · exact equality _ _ _ _ _
    exact fun _ => zero _ _ _ _

def single17 : Update (HayatePublic.single17 (g := g)) where
  put t a := ⟨pool t,a.product,a.gate,backend t a.backend⟩
  maps _ _ _ _ _ ok := ok
  keeps t a := by
    refine ⟨?_,rfl,?_,fun _ h => h,fun _ => rfl,fun _ _ h => h,fun _ _ _ _ h => h⟩
    · exact zero _ _ _ _
    intro _ _
    apply pair
    · exact zero _ _ _ _
    exact fun _ => equality _ _ _ _ _

def singleKey : Update (HayatePublic.singleKey (g := g)) where
  put t a := ⟨pool t,a.input,a.product,a.extract,backend t a.backend⟩
  maps _ _ _ _ _ ok := ok
  keeps t a := by
    refine ⟨?_,rfl,?_,fun _ h => h,fun _ => rfl,fun _ _ h => h,fun _ _ _ _ h => h⟩
    · apply pair
      · exact equality _ _ _ _ _
      exact fun _ => zero _ _ _ _
    exact fun _ _ => zero _ _ _ _

end
end FormalProof4FHE.HasteBoots.HayateUpdates
