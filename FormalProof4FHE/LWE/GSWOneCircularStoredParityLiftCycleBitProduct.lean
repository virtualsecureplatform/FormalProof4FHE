import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitModel

/-! # A product of separate features for selected output bits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))

/-- The right functions can differ from bit to bit. -/
def BitFeatures : Prop :=
  ∀ (j : I) (b : Bool), ∃ (u : Batch k → Y → Fin r → ℝ) (v : RightFn),
    ∀ a z w, (if f (save (a + (0,expand k (w-z)))) j = b then (1:ℝ) else 0) =
      u a z ⬝ᵥ v w

def takeBits (s : Secret k) : (↥S → Bool) := fun j ↦ s j.val

def agree (t : (↥S → Bool)) : ViewObserver k :=
  fun v ↦ pure (decide (takeBits k S (f v) = t))

theorem agree_read (t : (↥S → Bool)) (a : Batch k) :
    readout k (agree k f S t) a = if takeBits k S (f (save a)) = t then 1 else 0 := by
  by_cases h : takeBits k S (f (save a)) = t <;> simp [readout,agree,Sketch.accept,h]

theorem product_law (s : Secret k) (t : (↥S → Bool)) :
    (if takeBits k S s = t then (1:ℝ) else 0) =
      ∏ j : S, if s j.val = t j then (1:ℝ) else 0 := by
  by_cases h : takeBits k S s = t
  · simp only [ite_eq_left h,show ∀ j : S, s j.val = t j from fun j ↦ congrFun h j,
      ite_true,Finset.prod_const_one]
  rw [ite_eq_right h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

theorem agree_features (h : BitFeatures k r f) (t : (↥S → Bool)) (d : ℕ)
    (hd : d = r^S.card + 1) : Shared k (agree k f S t) d := by
  choose u v he using fun j : S ↦ h j.val (t j)
  let J' := Option (↥S → Fin r)
  let e : Fin d ≃ J' := Fintype.equivOfCardEq (by simp [J',hd])
  let L := fun (a : Batch k) (z : Y) (p : J') ↦
    p.elim (-(1/2:ℝ)) (fun q ↦ ∏ j, u j a z (q j))
  let H := fun (w : Y) (p : J') ↦ p.elim (1:ℝ) (fun q ↦ ∏ j, v j w (q j))
  refine ⟨fun a z j ↦ L a z (e j),fun w j ↦ H w (e j),?_⟩
  intro a z w
  rw [agree_read,product_law]
  simp only [he,dotProduct]
  rw [show (∑ j, L a z (e j) * H w (e j)) = ∑ p, L a z p * H w p from
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl),Fintype.sum_option]
  simp only [L,H,Option.elim_none,Option.elim_some,mul_one,← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (fun j b ↦ u j a z b * v j w b)]
  ring

theorem agree_size (t : (↥S → Bool)) (b : ℕ) (h : ∀ j, Builds (wires k) {fun v ↦ f v j} b) :
    Mixture (wires k) (agree k f S t) (N * (b+1+1)) := by
  let p := fun j (v : View k) ↦ f v (j : S).val = t j
  have ht (j : S) : Builds (wires k) {fun v ↦ decide (p j v)} (b+1) := by
    exact Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine (n := 0) (h j.val) (Builds.constant _ (t j)) (fun a b ↦ decide (a=b))
  have hg := IntervalCover.Circuit.Gates.Validation.every p ht
  have he : (fun v ↦ decide (∀ j, p j v)) = fun v ↦ decide (takeBits k S (f v) = t) := by
    funext v
    exact decide_eq_decide.mpr (funext_iff.symm)
  rw [he] at hg
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ v ↦ decide (takeBits k S (f v) = t),
    fun _ ↦ zero_le_one,by simp,fun _ ↦ hg.budget ?_,?_⟩
  · apply Nat.mul_le_mul_right
    simpa using Finset.card_le_univ S
  intro v
  simp [agree]

theorem widen {a b : ℕ} (h : Shared k D a) (hab : a ≤ b) : Shared k D b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨u,v,he⟩ := h
  refine ⟨fun x z ↦ Fin.append (u x z) (0 : Fin d → ℝ),
    fun w ↦ Fin.append (v w) (0 : Fin d → ℝ),?_⟩
  intro x z w
  rw [he]
  simp [dotProduct,Fin.sum_univ_add]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
