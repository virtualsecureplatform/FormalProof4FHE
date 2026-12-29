import FormalProof4FHE.LWE.GSWOneCircularExteriorSeedSecurity

/-! # Fixing raw mask and response digits without extra gates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCeiling
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalBits (bump digit)
open IntervalCover.Circuit.Gates.Decode (unpack)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Fixing selected raw digits by constants -/

section

variable (k : ℕ)
local notation "Obs" => HelperEntropy.Observation k
local notation "Bit" => Option (Fin (dimension k)) × Fin (count k) × Fin (width k)
local notation "get" => IntervalBits.read k

def step (u : Bit) (b : Bool) : Obs :=
  if b then bump k u.1 u.2.1 u.2.2.val else -bump k u.1 u.2.1 u.2.2.val

def force (u : Bit) (b : Bool) (X : Obs) :=
  if get X u = b then X else X + step k u b

theorem flip (X : Obs) (u : Bit) (b : Bool) : get (X + step k u b) u = !(get X u) := by
  have h (Z : Obs) : get (Z + bump k u.1 u.2.1 u.2.2.val) u = !(get Z u) :=
    IntervalBits.flip k Z _ _ u.2.2.isLt
  cases b
  · have he := h (X + -bump k u.1 u.2.1 u.2.2.val)
    rw [neg_add_cancel_right] at he
    rw [he,Bool.not_not]
    rfl
  exact h X

theorem same (X : Obs) (u v : Bit) (h : v ≠ u) (hx : get X u = false) :
    get (X + bump k u.1 u.2.1 u.2.2.val) v = get X v := by
  refine IntervalBits.elsewhere k X _ _ _ _ u.2.2.isLt v.2.2.isLt hx ?_
  rintro ⟨a,b,c⟩
  exact h (Prod.ext a (Prod.ext b (Fin.ext c)))

theorem digits (u : Bit) (b : Bool) (X : Obs) (v : Bit) :
    get (force k u b X) v = if v = u then b else get X v := by
  by_cases hv : v = u
  · subst v
    unfold force
    cases b <;> cases hx : get X u <;> simp [hx,flip]
  rw [ite_eq_right hv,force]
  split
  · rfl
  rename_i hx
  cases b
  · have hh : get (X + step k u false) u = false := by simp [flip,Bool.eq_true_of_not_eq_false hx]
    have he := same k _ u v hv hh
    simp only [step,Bool.false_eq_true,ite_false,neg_add_cancel_right] at he
    exact he.symm
  exact same k X u v hv (Bool.eq_false_iff.mpr hx)

def Sets (U : Finset (Bit)) (p : Obs → Obs) :=
  ∃ b : (Bit) → Bool, ∀ X v, get (p X) v = if v ∈ U then b v else get X v

theorem compose (U : Finset (Bit)) (u : Bit) (b : Bool) (p : Obs → Obs)
    (hp : Sets k U p) (hu : u ∉ U) : Sets k (insert u U) (p ∘ force k u b) := by
  obtain ⟨d,hd⟩ := hp
  refine ⟨fun v ↦ if v = u then b else d v,fun X v ↦ ?_⟩
  simp only [Function.comp_apply,hd,digits]
  by_cases h : v = u
  · simp [h,hu]
  simp [h]

end

/-! ## Replacing whole sets of low bits at zero gate cost -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "q" => modulus k
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "Bit" => Option (Fin (dimension k)) × Fin (count k) × Fin (width k)
local notation "get" => IntervalBits.read k
local notation "read" => unpack (native k) (publicSamples k)
local notation "cut" => width k - width (FreeSet.index k)

def plug (F : offer) (p : Obs → Obs) : offer := fun x ↦ F (save (p (read x)))

theorem plug_save (F : offer) (p : Obs → Obs) (X : Obs) :
    plug k F p (save X) = F (save (p X)) := by
  simp [plug,unpack,readView_storeTranscript]

theorem bit_read (u : Bit) (X : Obs) : bit u X = get X u := by
  obtain ⟨_|i,c,j⟩ := u <;>
    simp only [bit,word,IntervalBits.read,digit,IntervalBits.word,IntervalBits.bitAt,
      BitVec.getLsbD_ofNat,decide_eq_true j.isLt,Bool.true_and]

theorem wire (U : Finset (Bit)) {p : Obs → Obs} (hp : Sets k U p) :
    Builds S (pull (fun x ↦ save (p (read x))) S) 0 := by
  obtain ⟨b,hb⟩ := hp
  let z := fun x ↦ p (read x)
  have he : pull (fun x ↦ save (p (read x))) S = pull z (batch q N M W) := by
    unfold StoredParity.Circuit.wires stored pull z
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  rw [he]
  unfold pull batch
  rw [← Set.range_comp]
  have hc (u : Index N M W) : Builds S {bit u ∘ z} 0 := by
    by_cases hu : u ∈ U
    · simp only [Function.comp_def,z,bit_read,hb,ite_eq_left hu]
      exact .constant _ _
    apply Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
    refine ⟨_,⟨u,rfl⟩,?_⟩
    simp only [Function.comp_def,z,bit_read,hb,ite_eq_right hu,unpack]
  simpa only [mul_zero] using! bank _ hc

theorem size {F : offer} {r : ℕ} (hf : Mixture S F r)
    {U : Finset (Bit)} {p : Obs → Obs} (hp : Sets k U p) : Mixture S (plug k F p) r := by
  simpa only [zero_add,pure_bind] using! IntervalCover.Circuit.randomized
    (pure () : ProbComp Unit) (fun _ x ↦ save (p (read x))) F (fun _ ↦ wire k U hp) hf

theorem word_eq {x y : R} (h : ∀ j : Fin W,
    IntervalBits.bitAt k x j = IntervalBits.bitAt k y j) : x = y := by
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < W
  · exact h ⟨i,hi⟩
  have hp : q ≤ 2^i := by
    rw [show q = 2^W by unfold modulus; rfl]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow (x.val_lt.trans_le hp),Nat.testBit_lt_two_pow (y.val_lt.trans_le hp)]

theorem ext {X Y' : Obs} (h : ∀ u, get X u = get Y' u) : X = Y' := by
  refine Prod.ext ?_ ?_
  · exact Matrix.ext fun i c ↦ word_eq k (fun j ↦ h (some i,c,j))
  exact funext fun c ↦ word_eq k (fun j ↦ h (none,c,j))

def High (F : offer) := ∀ X Y' : Obs, (∀ u : Bit, cut ≤ u.2.2.val →
  get X u = get Y' u) → F (save X) = F (save Y')

def lower : Finset (Bit) := Finset.univ.filter fun u ↦ u.2.2.val < cut

theorem high (F : offer) {p : Obs → Obs} (hp : Sets k (lower k) p) : High k (plug k F p) := by
  obtain ⟨b,hb⟩ := hp
  intro X Y' he
  rw [plug_save,plug_save]
  suffices p X = p Y' by rw [this]
  apply ext
  intro u
  rw [hb,hb]
  split
  · rfl
  rename_i hu
  exact he u (le_of_not_gt (fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCeiling
