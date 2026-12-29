import FormalProof4FHE.LWE.GSWOneCircularDigitEraseSecurity

/-! # Averaging down to the stored gadget levels -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseOrder
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW

open DigitSlice (avg)

open DigitErase (FixedPart wash part)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (signal_product at_level at_public product gadgetBlock)

/-! ## Averaging the high digits independently in every response -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "q" => modulus k
local notation "Y" => Affine.Body k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Mask" => PlantedMasks.Mask k
local notation "plan" => Fin (count k) → ℕ
local notation "stepAt" d:arg c:arg j:arg => Function.update d c j

def lift (d : plan) (u : Y) : Y := fun c ↦ 2^(d c) * u c

theorem lift_add (d : plan) (u v : Y) : lift k d (u+v) = lift k d u + lift k d v := by
  funext c
  simp [lift,mul_add]

theorem lift_one (d : plan) (c : Col) (a : R) :
    lift k d (Pi.single c a) = Pi.single c (2^(d c)*a) := by
  funext t
  by_cases ht : t = c <;> simp [ht,lift]

/-- The observer keeps d c low digits of response c. All mask bits
remain unchanged in this averaging operation. -/
noncomputable def smooth (F : Fun) (d : plan) : Fun := fun X ↦
  𝔼 u : Y, F (X.1,X.2 + lift k d u)

theorem stable (F : Fun) (d : plan) (A : Mask) (y v : Y) :
    smooth k F d (A,y + lift k d v) = smooth k F d (A,y) := by
  refine Fintype.expect_equiv (Equiv.addLeft v) _ _ fun u ↦ ?_
  simp only [Equiv.coe_addLeft,lift_add,add_assoc]

theorem at_column (F : Fun) (d : plan) (A : Mask) (y : Y) (c : Col) (a : R) :
    smooth k F d (A,y + Pi.single c (2^(d c)*a)) = smooth k F d (A,y) := by
  rw [← lift_one,stable]

theorem start (F : Fun) : smooth k F (fun _ ↦ W) = F := by
  have he : (2:R)^W = 0 := by
    rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow,
      show 2^W = q by unfold modulus; rfl,ZMod.natCast_self]
  have hz (u : Y) : lift k (fun _ ↦ W) u = 0 := by funext c; simp [lift,he]
  funext X
  simp [smooth,hz]

theorem unchanged (F : Fun) (d : plan) (c : Col) :
    wash k c (d c) (smooth k F d) = smooth k F d := by
  funext X
  simp only [DigitErase.wash,avg,DigitErase.runAt,zero_add,at_column,Prod.mk.eta,
    Finset.expect_const Finset.univ_nonempty]

theorem commute (F : Fun) (d : plan) (c : Col) (j : ℕ) :
    wash k c j (smooth k F d) = smooth k (wash k c j F) d := by
  funext X
  simp only [DigitErase.wash,avg,DigitErase.runAt,smooth]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun u _ ↦ Finset.expect_congr rfl fun a _ ↦ by
    rw [add_right_comm]

theorem erase (F : Fun) (d : plan) (c : Col) (j : ℕ) (hd : d c = j+1) :
    wash k c j (smooth k F d) = smooth k F (stepAt d c j) := by
  let e := stepAt d c j
  have hp (u : Y) :
      lift k d u = lift k e u + Pi.single c (2^j * u c) := by
    funext t
    by_cases ht : t = c
    · subst t
      simp only [lift,hd,e,Function.update_self,Pi.add_apply,Pi.single_eq_same]
      ring
    simp [lift,e,ht]
  have he : wash k c j (smooth k F e) = smooth k F e := by
    simpa only [e,Function.update_self] using unchanged k F e c
  change _ = smooth k F e
  rw [← he,commute,commute]
  funext X
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  simp only [hp,← add_assoc,DigitErase.wash_move]
  simpa only [zero_add,DigitErase.wash] using
    DigitSlice.periodic k j (DigitErase.runAt k F c (X.1,X.2 + lift k e u)) 0 (u c)

theorem step_eq (F : Fun) (d : plan) (c : Col) (j : ℕ) (hd : d c = j+1) :
    smooth k F d - smooth k F (stepAt d c j) = part k c j (smooth k F d) := by
  have he := unchanged k F d c
  rw [hd] at he
  rw [DigitErase.part,he,erase k F d c j hd]

end

/-! ## The endpoint needed for the actual stored signal -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "plan" => Fin (count k) → ℕ
local notation "stepAt" d:arg c:arg j:arg => Function.update d c j
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

def stop (c : Col) :=
  match NativePad.field k c with
  | none => W
  | some (_,_,l) => l.val

theorem public_kept (i : Fin pub) :
    stop k (publicColumn g (n := N) (p := pub) i) = W := by
  simp [stop,NativePad.field_public]

theorem level (i : Fin N) (a : Fin (N+1)) (l : Level) :
    stop k (levelRow k (i,a) l) = l.val := by
  simp [stop,NativePad.field_level]

theorem fits : stop k ≤ fun _ ↦ W := by
  intro c
  apply NativePad.columns k (P := fun t ↦ stop k t ≤ W) _ _ c
  · intro i
    exact (public_kept k i).le
  intro i a l
  rw [level]
  exact l.isLt.le

theorem divisible (s : Ks) (c : Col) : ∃ a : R, signal s c = 2^(stop k c)*a := by
  rw [← signal_product]
  apply NativePad.columns k (P := fun t ↦
    ∃ a : R, (gadgetBlock k *ᵥ product k s) t = 2^(stop k t)*a) _ _ c
  · intro i
    exact ⟨0,by rw [at_public,mul_zero]⟩
  intro i a l
  rw [at_level,level]
  split
  · exact ⟨_,rfl⟩
  exact ⟨-(product k s (i,a)),by rw [neg_mul,mul_neg]⟩

theorem complete (F : Fun) {d : plan} (hd : d ≤ stop k) : FixedPart k (smooth k F d) := by
  intro s A v
  choose a ha using divisible k s
  have he : signal s = lift k d (fun c ↦ 2^(stop k c-d c)*a c) := by
    funext c
    change signal s c = 2^(d c)*(2^(stop k c-d c)*a c)
    rw [ha,← mul_assoc,← pow_add,Nat.add_sub_of_le (hd c)]
  rw [he,stable]

def cost (d : plan) := ∑ c, d c

theorem cost_start : cost k (fun _ ↦ W) = M*W := by simp [cost]

theorem cost_step (d : plan) (c : Col) (j : ℕ) (hd : d c = j+1) :
    cost k d = 1 + cost k (stepAt d c j) := by
  let v := Finset.univ (α := Col)
  have hc : c ∈ v := Finset.mem_univ _
  have hh : cost k d = d c + ∑ a ∈ v \ {c}, d a := by
    simpa only [cost,Function.update_eq_self] using Finset.sum_update_of_mem hc d (d c)
  rw [hh,hd,cost,Finset.sum_update_of_mem hc]
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseOrder
