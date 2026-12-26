import FormalProof4FHE.LWE.GSWOneCircularNativeRoundingReduction

/-! # Decision scores with deterministic rounding -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open StoredParity.Circuit.Correction (Batch)
open StoredParity.Circuit.Correction.Affine (Secret)
open StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open IntervalCover.Circuit.Gates.Decode (unpack)
open Extrapolate (score)
open Sketch (accept)

/-! ## Uniform data before and after filling low response bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Secret k
local notation "U" => (Fin M → ZMod (2 * radius k))
local notation "sMask" => Matrix (Fin N) (Fin M) (ZMod (radixSize k))
local notation "sBody" => Fin M → ZMod (radixSize k)
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool

def clear (b : sBody) : sBody := b - liftBody k (lowBody k b)

theorem low_add (hk : 1 ≤ k) (b a : sBody) :
    lowBody k (b + a) = lowBody k b + lowBody k a := by
  funext j
  simp only [lowBody_cast k hk,Pi.add_apply,map_add]

theorem low_lift (hk : 1 ≤ k) (z : U) : lowBody k (liftBody k z) = z := by
  funext j
  rw [lowBody_cast k hk,liftBody,map_natCast,ZMod.natCast_zmod_val]

theorem low_clear (hk : 1 ≤ k) (b : sBody) : lowBody k (clear k b) = 0 := by
  funext j
  rw [lowBody_cast k hk,clear,Pi.sub_apply,map_sub,← lowBody_cast k hk,
    ← lowBody_cast k hk,low_lift k hk,sub_self,Pi.zero_apply]

theorem clear_plus (hk : 1 ≤ k) (b a : sBody) (ha : lowBody k a = 0) :
    clear k (b + a) = clear k b + a := by
  rw [clear,low_add k hk,ha,add_zero,clear]
  abel

theorem low_uniform (hk : 1 ≤ k) (P : (U) → ℝ) :
    (𝔼 b, P (lowBody k b)) = 𝔼 z, P z := by
  calc
    _ = 𝔼 z, 𝔼 b, P (lowBody k (b + liftBody k z)) := by
      simp_rw [addRight (fun b ↦ P (lowBody k b))]
      rw [Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      simp_rw [low_add k hk,low_lift k hk,addLeft]
      rw [Finset.expect_const Finset.univ_nonempty]

theorem high_invariant (hk : 1 ≤ k) (P : (sBody) → ℝ) (a : sBody)
    (ha : lowBody k a = 0) : (𝔼 b, P (clear k b + a)) = 𝔼 b, P (clear k b) := by
  simp_rw [← clear_plus k hk _ _ ha]
  exact addRight (fun b ↦ P (clear k b)) _

theorem restore (hk : 1 ≤ k) (P : (sBody) → ℝ) :
    (𝔼 z, 𝔼 b, P (clear k b + liftBody k z)) = 𝔼 b, P b := by
  rw [← low_uniform k hk (fun z ↦ 𝔼 b, P (clear k b + liftBody k z))]
  have he (a : sBody) :
      (𝔼 b, P (clear k b + liftBody k (lowBody k a))) = 𝔼 b, P (clear k b + a) := by
    rw [← high_invariant k hk (fun x ↦ P (x + liftBody k (lowBody k a))) _
      (low_clear k hk a)]
    simp only [add_assoc, show clear k a + liftBody k (lowBody k a) = a from sub_add_cancel _ _]
  simp_rw [he]
  rw [Finset.expect_comm]
  simp_rw [addLeft]
  rw [Finset.expect_const Finset.univ_nonempty]

noncomputable def reference (f : Fn) :=
  𝔼 A : sMask, 𝔼 b : sBody, yes (f (A,clear k b))

noncomputable def response (f : Fn) (s : Ks) :=
  (𝔼 A, yes (f (roundedKey k s A))) - reference k f

noncomputable def difference (f : Fn) := 𝔼 s, response k f s

end

/-! ## Comparison at a fixed set bit -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Secret k
local notation "U" => (Fin M → ZMod (2 * radius k))
local notation "sMask" => Matrix (Fin N) (Fin M) (ZMod (radixSize k))
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool
local notation "pivot" => Fin (dimension k)

theorem remove_low (f : Fn) (i : pivot) :
    (𝔼 X, yes (f (undither k i X))) = reference k f := by
  rw [prod,Finset.expect_comm,reference]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro b _
  exact Fintype.expect_equiv (Equiv.subRight (Sketch.patch i (liftBody k (lowBody k b))))
    _ _ (fun _ ↦ rfl)

theorem supply_low (hk : 1 ≤ k) (f : Fn) (i : pivot) :
    (𝔼 z, reference k (f ∘ dither k i z)) = 𝔼 X, yes (f X) := by
  have he (z : U) : reference k (f ∘ dither k i z) =
      𝔼 A : sMask, 𝔼 b, yes (f (A,clear k b + liftBody k z)) :=
    Fintype.expect_equiv (Equiv.addRight (Sketch.patch i (liftBody k z))) _ _ (fun _ ↦ rfl)
  simp_rw [he]
  rw [Finset.expect_comm,prod]
  exact Finset.expect_congr rfl fun A _ ↦ restore k hk (fun b ↦ yes (f (A,b)))

theorem response_down (hk : 1 ≤ k) (f : Fn) (s : Ks) (i : pivot) (hi : s i = true) :
    compact k (f ∘ undither k i) s = response k f s := by
  rw [compact,prob,Function.comp_def,remove_low,
    undither_law k s i hk hi (fun X ↦ yes (f X)),avg]
  rfl

theorem response_up (hk : 1 ≤ k) (f : Fn) (s : Ks) (i : pivot) (hi : s i = true) :
    (𝔼 z, response k (f ∘ dither k i z) s) = compact k f s := by
  simp only [response,Finset.expect_sub_distrib,supply_low k hk,compact,prob]
  rw [← dither_law k s i hk hi (fun X ↦ yes (f X))]
  simp only [avg,Function.comp_apply]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
