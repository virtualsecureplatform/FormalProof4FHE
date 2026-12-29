module
public import FormalProof4FHE.HasteBoots.HayateReopen

@[expose] public section
/-!
# Retaining the same sampled proof when the cache grows

This lemma keeps the original packet, its claimed equations and
its old word snapshots unchanged. Only the cache used for checking
its submitted paths is enlarged.
-/
namespace FormalProof4FHE.HasteBoots.HayateOpeningGrowth

open HayateGoldSix (K)
open HayateScript (Script)
open HayateAuthenticated (Main Key)
open HayateReplayPaths (Replays last)
open HayateRecheck (link verified)
open HayateReverify (Keeps)
open HayateVerification (Check)
open WhirMultiProof (Cache)
open WhirCacheAgreement (Extends)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

variable {prof : Protocol16BlowupProfile} {r g : ℕ} {old final : Cache}

theorem step {A : Type} {bs cs : List Bool} {loss : Cache → Prop}
    {x : Script A bs} {f : A → Script Prop cs} {u : ∀ z, Check (f z) loss}
    (h : ∀ z, Keeps old final (u z) (u z)) :
    Keeps old final (Check.bind x u) (Check.bind x u) := fun _ ok => h _ _ ok

theorem stage {bs : List Bool} {loss : Cache → Prop} {d : ℕ}
    {p : HayateStage.Stage d r bs} {u : ∀ w z, Check (p.opening.program w z) loss}
    (h : ∀ w z, Keeps old final (u w z) (u w z)) :
    Keeps old final (Check.stage p u) (Check.stage p u) :=
  fun _ ok => ⟨ok.1,h _ _ _ ok.2⟩

variable (le : Extends old final) (m : Main prof r) (v : Key prof g) (small : g ≤ 1024)
include le

theorem initial {b n : ℕ} {lift : Bool} {a : HayateInitial.Source lift b n}
    (p : a.Proof) {ix : List ℕ} (ok : p.check old ix) : p.check final ix :=
  ⟨fun i => link le (ok.links i),fun i => verified le (ok.trees i) (a.old i)⟩

theorem rotation (coeff : Fin r → K) : Replays old final (m.auth coeff) (m.auth coeff) := by
  apply HayateReplayPaths.next
  · exact ⟨rfl,rfl,fun _ ok => initial le m.blocks ok⟩
  apply HayateReplayPaths.next
  · exact ⟨rfl,rfl,fun _ ok => verified le ok final⟩
  apply HayateReplayPaths.next
  · exact ⟨rfl,rfl,fun _ ok => verified le ok final⟩
  apply last
  exact ⟨rfl,rfl,fun _ ok => verified le ok final⟩

theorem switching (eta : K) : Replays old final (v.auth eta) (v.auth eta) := by
  apply HayateReplayPaths.next
  · exact ⟨rfl,rfl,fun _ ok => initial le v.blocks ok⟩
  apply HayateReplayPaths.next
  · exact ⟨rfl,rfl,fun _ ok => verified le ok final⟩
  apply last
  exact ⟨rfl,rfl,fun _ ok => verified le ok final⟩

theorem main : Keeps old final m.check m.check := by
  apply stage
  intro w z
  apply step
  intro x
  apply step
  intro y
  apply step
  intro coins
  exact HayateReverify.opened (rotation le m _)

theorem key : Keeps old final (v.check small) (v.check small) := by
  apply stage
  intro w z
  apply step
  intro c
  exact HayateReverify.opened (switching le v _)

end
end FormalProof4FHE.HasteBoots.HayateOpeningGrowth
