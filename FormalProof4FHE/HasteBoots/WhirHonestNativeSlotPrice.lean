module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskPrice
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRun

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSlotPrice
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeSeed (Recipe setup ready shape same item route)
open WhirHonestNativeBounds (small cells length)
open WhirHonestPackageSampler (left right)
open WhirHonestGateCover (padding capacity upper bound)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestCompleteCollect (base)
open WhirHonestCompleteJoint (calls candidates)
open WhirHonestPackageRun (InputPlan)
open WhirFixedAssignment (Fixed)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeMaskPrice (registeredLimit numericRegistered reserve)
open WhirHonestNativePairedPrice (extra)
open WhirHonestQueryBounds (sampling)
open WhirHonestCompleteClear (risk)
noncomputable section

/-- The native selector has one image even when the digest ranges
over its whole type. Count the two padding banks just once. -/
theorem single (u : Fixed) (items : Unit → InputPlan u)
    (l : small u.base.br) (r : small u.base.ks) :
    capacity u items ≤ 2^58 := by
  have each (j : Unit) : padding u (items j) ≤ 2^57 :=
    Nat.add_le_add (cells (left (items j)) l) (cells (right (items j)) r)
  have total : ∑ j, padding u (items j) ≤ 2^57 :=
    (Finset.sum_le_sum (fun j _ => each j)).trans (by simp)
  exact (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (length u.base.br) (length u.base.ks)) 1) total).trans (by decide)

variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe)
local notation "R" => setup t x y v
local notation "ok" => ready t x y v
local notation "F" => fixed (base R ok)
local notation "Static" => item t x y v

theorem space : calls R ok * candidates R ok ≤ 2^105 := by
  let h := shape t x y v
  have small : capacity F Static ≤ 2^58 := single _ _ h.br h.ks
  have narrow : candidates R ok ≤ 2^58 := by
    unfold candidates
    rw [same]
    exact (Finset.card_le_card (upper F Static route)).trans ((bound _ _).trans small)
  change _ ≤ 2^47 * 2^58
  exact Nat.mul_le_mul (WhirHonestNativeRun.calibrated t x y v).charge narrow

theorem total :
    (risk 9 (2^46) + sampling (base R ok) (WhirHonestStreamDesign.Request.layout R)) +
      extra + reserve ≤ registeredLimit := by
  let h := WhirHonestNativeRun.calibrated t x y v
  unfold sampling
  rw [h.same,show (WhirHonestNativeSample.publicPlan R ok t x y).base.fuel = 9 from v.fuel]
  exact numericRegistered (calls R ok) (candidates R ok) h.charge (space t x y v)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSlotPrice
