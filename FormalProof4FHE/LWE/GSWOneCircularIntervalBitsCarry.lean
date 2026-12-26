import FormalProof4FHE.LWE.GSWOneCircularIntervalDepthSecurity

/-! # Digitwise cancellation under a hidden active slot -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalBits
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open GSWQuadraticPreimageGSW
open NativeParity (offset offset_run)
open NativePatch (patch)
open NativeHints (address response)
open NativeInterior (outside outside_offset)
open NativeBlock (Price)
open IntervalCover (radiusAt noise)
open IntervalDepth (law observe)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Changing a single binary digit without a carry -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "q" => modulus k
local notation "R" => ZMod (modulus k)

theorem no_carry (x j t : ℕ) (hx : x.testBit j = false) (ht : t ≠ j) :
    (2^j + x).testBit t = x.testBit t := by
  rcases lt_or_gt_of_ne ht with h|h
  · exact Nat.testBit_two_pow_add_gt h _
  let a := x / 2^(j+1)
  let b := x % 2^(j+1)
  have hb : b < 2^(j+1) := Nat.mod_lt _ (by positivity)
  have hl : b < 2^j := by
    by_contra! he
    have hu := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt he hb
    simp [b,Nat.testBit_mod_two_pow,hx] at hu
  have hc : 2^j + b < 2^(j+1) := by rw [pow_succ]; omega
  have he : x = 2^(j+1)*a + b := (Nat.div_add_mod x _).symm
  rw [he,add_left_comm,Nat.testBit_two_pow_mul_add _ hc,Nat.testBit_two_pow_mul_add _ hb,
    ite_eq_right (by omega),ite_eq_right (by omega)]

def bitAt (x : R) (j : ℕ) := x.val.testBit j

theorem bit_add (x : R) {j t : ℕ} (hj : j < W) (ht : t < W) :
    bitAt k (x + 2^j) t = (2^j + x.val).testBit t := by
  have hq : q = 2^W := by unfold modulus; rfl
  have hv : ((2:R)^j).val = 2^j := by
    rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow,ZMod.val_natCast_of_lt
      ((Nat.pow_lt_pow_right (by decide : 1 < 2) hj).trans_eq hq.symm)]
  rw [bitAt,ZMod.val_add,hv,Nat.add_comm x.val,
    congrArg (fun m ↦ (2^j + x.val) % m) hq,Nat.testBit_mod_two_pow]
  simp [ht]

theorem toggle (x : R) {j : ℕ} (hj : j < W) :
    bitAt k (x + 2^j) j = !(bitAt k x j) := by
  rw [bit_add k x hj hj,Nat.testBit_two_pow_add_eq]
  rfl

theorem other (x : R) {j t : ℕ} (hj : j < W) (ht : t < W)
    (hx : bitAt k x j = false) (hne : t ≠ j) :
    bitAt k (x + 2^j) t = bitAt k x t := by
  rw [bit_add k x hj ht]
  exact no_carry _ _ _ hx hne

end

/-! ## The affected digit can be in the response or in any active mask row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Raw" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Slot" => Option (Fin (dimension k))

def word (X : Raw) (r : Slot) (c : Col) : R :=
  match r with
  | none => X.2 c
  | some i => X.1 i c

def digit (X : Raw) (r : Slot) (c : Col) (j : ℕ) := bitAt k (word k X r c) j

def unitAt (c : Col) (j : ℕ) : Body := Pi.single c ((2:R)^j)

def bump (r : Slot) (c : Col) (j : ℕ) : Raw :=
  match r with
  | none => (0,unitAt k c j)
  | some i => (NativeFixedBody.patch k i (unitAt k c j),0)

theorem cell (X : Raw) (r a : Slot) (c d : Col) (j : ℕ) :
    word k (X + bump k r c j) a d =
      word k X a d + if a = r ∧ d = c then 2^j else 0 := by
  cases r <;> cases a <;>
    simp [word,bump,unitAt,NativeFixedBody.patch,Pi.single_apply]
  split_ifs <;> simp_all

theorem flip (X : Raw) (r : Slot) (c : Col) {j : ℕ} (hj : j < W) :
    digit k (X + bump k r c j) r c j = !(digit k X r c j) := by
  simp only [digit,cell,and_self,ite_true,toggle k _ hj]

theorem elsewhere (X : Raw) (r a : Slot) (c d : Col) {j t : ℕ}
    (hj : j < W) (ht : t < W) (hx : digit k X r c j = false)
    (he : ¬(a = r ∧ d = c ∧ t = j)) :
    digit k (X + bump k r c j) a d t = digit k X a d t := by
  unfold digit
  rw [cell]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact other k _ hj ht hx fun h ↦ he ⟨rfl,rfl,h⟩
  rw [add_zero]

/-- The response is always eligible. A mask row must have a set secret bit. -/
def Active (s : Ks) (r : Slot) :=
  match r with
  | none => True
  | some i => s i = true

def Idle (F : Fun) (r : Slot) (c : Col) (j : ℕ) :=
  ∀ X, digit k X r c j = false → F (X + bump k r c j) = F X

def part (F : Fun) (r : Slot) (c : Col) (j : ℕ) (b : Bool) : Fun :=
  fun X ↦ if digit k X r c j = b then F X else 0

theorem keep (F : Fun) (r a : Slot) (c : Col) {j t : ℕ} (hj : j < t)
    (ht : t < W) (b : Bool) (h : Idle k F a c t) :
    Idle k (part k F r c j b) a c t := by
  intro X hx
  unfold part
  rw [elsewhere k X a r c c ht (hj.trans ht) hx (fun h ↦ hj.ne h.2.2),h X hx]

end

/-! ## Pairing the two values of one hidden digit -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "q" => modulus k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Raw" => HelperEntropy.Observation k
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Slot" => Option (Fin (dimension k))

def frame (s : Ks) (v : Body) (A : Mask) : Raw := (A,binaryEmbed s ᵥ* A + v)

noncomputable def mass (F : Fun) (s : Ks) (v : Body) := 𝔼 A, F (frame k s v A)

theorem split (F : Fun) (s : Ks) (v : Body) (r : Slot) (c : Col) (j : ℕ) :
    mass k F s v = mass k (part k F r c j false) s v + mass k (part k F r c j true) s v := by
  unfold mass
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  unfold part
  cases digit k (frame k s v A) r c j <;> simp

theorem translate (F : Fun) (s : Ks) (v : Body) (Y : Raw) :
    mass k F s (v + offset s Y) = 𝔼 A, F (frame k s v A + Y) := by
  symm
  refine Fintype.expect_equiv (Equiv.addRight Y.1) _ _ fun A ↦ ?_
  unfold frame
  rw [NativeParity.move_body]
  simp only [Equiv.coe_addRight,Prod.mk_add_mk,add_zero,add_assoc]

theorem balance (F : Fun) (s : Ks) (v : Body) (r : Slot) (c : Col) {j : ℕ}
    (hj : j < W) (h : Idle k F r c j) :
    mass k (part k F r c j true) s (v + offset s (bump k r c j)) =
      mass k (part k F r c j false) s v := by
  rw [translate]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  unfold part
  rw [flip k _ _ _ hj]
  cases hx : digit k (frame k s v A) r c j with
  | false => simpa only [Bool.not_false,ite_true] using h _ hx
  | true => simp

theorem signed (s : Ks) (r : Slot) (c : Col) (j : ℕ) (hr : Active k s r) :
    offset s (bump k r c j) = unitAt k c j ∨ offset s (bump k r c j) = -unitAt k c j := by
  cases r with
  | none => exact .inl (by simp [NativeParity.offset,bump])
  | some i =>
    change s i = true at hr
    exact .inr (by simp [NativeParity.offset,bump,NativeFixedBody.inserted k i s hr])

theorem twice (c : Col) (j : ℕ) :
    unitAt k c (j+1) = unitAt k c j + unitAt k c j := by
  simp [unitAt,pow_succ,mul_two,Pi.single_add]

theorem vanished (c : Col) : unitAt k c W = 0 := by
  have hh : (2:R)^W = 0 := by
    rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow,
      show 2^W = q by unfold modulus; rfl,ZMod.natCast_self]
  simp [unitAt,hh]

end

/-! ## Changing an entire phase using one hidden bit at each digit -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ

theorem swap (P Q : Body → ℝ) (u : Body) (v : Body)
    (h : (∀ x, P (x+u) = Q x) ∨ (∀ x, P (x + -u) = Q x))
    (ha : ∀ x, P (x + (u+u)) = P x) :
    Q (v+u) + P (v+u) = Q v + P v := by
  rcases h with h|h
  · rw [← h (v+u),h v,add_assoc,ha,add_comm (P v)]
  have he : P (v+u) = P (v + -u) := by
    rw [← ha (v + -u),show v + -u + (u+u) = v+u by abel]
  rw [← h (v+u),show v + u + -u = v by abel,he,h v,add_comm (P v)]

def Covered (F : Fun) (s : Ks) (c : Col) (l : ℕ) :=
  ∀ j, l ≤ j → j < W → ∃ r, Active k s r ∧ Idle k F r c j

theorem cancel (s : Ks) (c : Col) {l : ℕ} (hl : l ≤ W) :
    ∀ F, Covered k F s c l → ∀ v,
      mass k F s (v + unitAt k c l) = mass k F s v := by
  induction hl using Nat.decreasingInduction with
  | self =>
    intro F _ v
    rw [vanished,add_zero]
  | of_succ j hj ih =>
    intro F h v
    obtain ⟨r,hr,hF⟩ := h j le_rfl hj
    rw [split k F s _ r c j,split k F s v r c j]
    apply swap k (fun v ↦ mass k (part k F r c j true) s v)
      (fun v ↦ mass k (part k F r c j false) s v)
    · have hb := fun x ↦ balance k F s x r c hj hF
      rcases signed k s r c j hr with he|he
      · rw [he] at hb
        exact .inl hb
      rw [he] at hb
      exact .inr hb
    intro x
    rw [← twice]
    refine ih _ ?_ x
    intro t ht hw
    obtain ⟨a,ha,hf⟩ := h t (by omega) hw
    exact ⟨a,ha,keep k F r a c ht hw true hf⟩

theorem negative (s : Ks) (c : Col) {l : ℕ} (hl : l ≤ W)
    (F : Fun) (h : Covered k F s c l) (v : Body) :
    mass k F s (v - unitAt k c l) = mass k F s v := by
  simpa using (cancel k s c hl F h (v - unitAt k c l)).symm

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalBits
