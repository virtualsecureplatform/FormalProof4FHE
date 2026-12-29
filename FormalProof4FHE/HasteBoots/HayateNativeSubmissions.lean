module
public import FormalProof4FHE.HasteBoots.HayateSubmissions

@[expose] public section
/-!
# Announcements before the opening in each native layout

Gate and repetition indices are local to their phase. The
switching check receives the public extraction maps first,
then the product messages. Singleton proofs skip the shared fold.
-/
namespace FormalProof4FHE.HasteBoots.HayateSubmissions

open HayateProfiles (Tape)
open HayateRole (Role)
open HayateRolePrefix (Early Late Seen)
open HayateStage (Stage)
open HayateStagePrefix (Format)
open HayateNamed (Schema)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update pool)
open HayateParcel (Parcel)
open HayateGkr (Output)
open HayateLabels (printer)
open HayatePublication (Policy project Index)
open HayateHistory (Page)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateNative (Batch Fused Prefixed Switching)
open HayateNativePrefix
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

open HayateDelivered
open HayateStage (mainBill keyBill)

variable {g : ℕ}

def single16 : Fields (HayateUpdates.single16 (g := g)) start16 end16 where
  Intro := _
  Final := _
  introData p := plain p.product
  finalData p := gate p.gate
  restored _ _ := rfl
  early p q s t l eq h := by
    simp only [start16,HayateGuide.Guide.pull,HayateUpdates.single16,eq]
    exact simple (mainBill 162) _ _ _ _ h
  late p q s t x y z w l eq h := by
    simp only [end16,HayateGuide.Guide.pull,HayateUpdates.single16,eq]
    exact fused (mainBill 162) _ _ _ _ h

def single17 : Fields (HayateUpdates.single17 (g := g)) start17 end17 where
  Intro := _
  Final := _
  introData p := plain p.product
  finalData p := sums p.gate
  restored _ _ := rfl
  early p q s t l eq h := by
    simp only [start17,HayateGuide.Guide.pull,HayateUpdates.single17,eq]
    exact simple (mainBill 156) _ _ _ _ h
  late p q s t x y z w l eq h := by
    simp only [end17,HayateGuide.Guide.pull,HayateUpdates.single17,eq]
    exact prefix_gate (mainBill 156) _ _ _ _ h

def singleKey : Fields (HayateUpdates.singleKey (g := g)) startKey endKey where
  Intro := _
  Final := _
  introData p i := (p.input,plain p.product (i-8))
  finalData p := product p.extract
  restored _ _ := rfl
  early p q s t l eq h := by
    obtain ⟨same,proof⟩ := Prod.mk.inj h
    unfold startKey
    apply both
    · intro _
      exact Prod.mk.injEq .. |>.mpr ⟨eq,same⟩
    intro _
    simp only [HayateGuide.Guide.pull,HayateUpdates.singleKey,eq]
    apply simple keyBill
    rw [List.length_drop]
    exact proof
  late p q s t x y z w l eq h := by
    simp only [endKey,HayateGuide.Guide.pull,HayateUpdates.singleKey,eq]
    exact multiple keyBill _ _ _ _ h

variable (b : Batch)

def prefixData : Fields (HayateUpdates.prefixed (g := g) b) (first17 b) (last17 b) where
  Intro := _
  Final := _
  introData p := shared p.shared
  finalData p := sums p.extra
  restored _ _ := rfl
  early p q s t l eq h := by
    simp only [first17,HayateGuide.Guide.pull,HayateUpdates.prefixed,eq]
    exact repeated _ _ _ _ h
  late p q s t x y z w l eq h := by
    simp only [last17,HayateGuide.Guide.pull,HayateUpdates.prefixed,eq]
    exact prefix_gate (mainBill b.rows17) _ _ _ _ h

def fusedData : Fields (HayateUpdates.fused (g := g) b) (first16 b) (last16 b) where
  Intro := _
  Final := _
  introData p := shared p.shared
  finalData p := each 37 (fun i => gate (p.gates i))
  restored _ _ := rfl
  early p q s t l eq h := by
    simp only [first16,HayateGuide.Guide.pull,HayateUpdates.fused,eq]
    exact repeated _ _ _ _ h
  late p q s t x y z w l eq h := by
    unfold last16
    apply HayateDelivered.sequence
    intro i lo hi
    simp only [HayateGuide.Guide.pull,HayateUpdates.fused,eq]
    exact fused (mainBill b.rows16) _ _ _ _ (atIndex h i lo hi)

def keyData : Fields (HayateUpdates.switching (g := g) b) (firstKey b) (lastKey b) where
  Intro := _
  Final := _
  introData p i :=
    (p.input,shared p.shared (i - (HayateCollect.calls (List.replicate 8 false) b.gates).length))
  finalData p := each 9 (fun i => product (p.extracts i))
  restored _ _ := rfl
  early p q s t l eq h := by
    obtain ⟨same,proof⟩ := Prod.mk.inj h
    unfold firstKey
    apply both
    · intro _
      apply HayateDelivered.sequence
      intro i _ _
      exact Prod.mk.injEq .. |>.mpr ⟨eq,congrFun same i⟩
    intro _
    simp only [HayateGuide.Guide.pull,HayateUpdates.switching,eq]
    apply repeated
    rw [List.length_drop]
    exact proof
  late p q s t x y z w l eq h := by
    unfold lastKey
    apply HayateDelivered.sequence
    intro i lo hi
    simp only [HayateGuide.Guide.pull,HayateUpdates.switching,eq]
    exact multiple keyBill _ _ _ _ (atIndex h i lo hi)

end
end FormalProof4FHE.HasteBoots.HayateSubmissions
