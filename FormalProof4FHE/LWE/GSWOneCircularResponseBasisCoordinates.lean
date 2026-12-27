import FormalProof4FHE.LWE.GSWOneCircularLocalLevelsSecurity

/-! # A simultaneous estimate for arbitrary linear combinations of directions -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseBasis
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open LocalLevels (Active Internal Affected delta proxy change gap Paid Valid)
open IntervalBits (mass frame bitAt)
open DigitSlice (coefficient bill)
open WindowMask (SmallMean)

/-! ## A change of coordinates in one mask column and its response -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "RingK" => ZMod (modulus k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k

local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "Raw" => HelperEntropy.Observation k

def shift (c : Col) (g u : Y) := u + u c • (g - Pi.single c 1)
def unshift (c : Col) (g u : Y) := u - u c • (g - Pi.single c 1)

theorem pivot {c : Col} {g : Y} (hg : g c = 1) (u : Y) : shift k c g u c = u c := by
  simp [shift,hg]

theorem cancel {c : Col} {g : Y} (hg : g c = 1) (u : Y) :
    unshift k c g (shift k c g u) = u := by
  rw [unshift,pivot k hg,shift,add_sub_cancel_right]

theorem cancel' {c : Col} {g : Y} (hg : g c = 1) (u : Y) :
    shift k c g (unshift k c g u) = u := by
  have h : unshift k c g u c = u c := by simp [unshift,hg]
  rw [shift,h,unshift,sub_add_cancel]

theorem add (c : Col) (g u v : Y) :
    shift k c g (u+v) = shift k c g u + shift k c g v := by
  simp only [shift,Pi.add_apply,add_smul]
  abel

theorem single (c : Col) (g : Y) (b : RingK) :
    shift k c g (Pi.single c b) = b • g := by
  have h : (b • Pi.single c (1:RingK) : Y) = Pi.single c b := by
    ext i
    by_cases hi : i = c <;> simp [hi]
  rw [shift,Pi.single_eq_same,smul_sub,h]
  abel

def masksAt (c : Col) (g : Y) (A : Mask) : Mask := fun i ↦ shift k c g (A i)

def perm {c : Col} {g : Y} (hg : g c = 1) : Equiv.Perm Mask where
  toFun := masksAt k c g
  invFun := fun A i ↦ unshift k c g (A i)
  left_inv := fun A ↦ funext fun i ↦ cancel k hg (A i)
  right_inv := fun A ↦ funext fun i ↦ cancel' k hg (A i)

theorem mul (c : Col) (g : Y) (A : Mask) (s : Ks) :
    binaryEmbed s ᵥ* masksAt k c g A = shift k c g (binaryEmbed s ᵥ* A) := by
  ext i
  simp only [vecMul,shift,masksAt,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

def input (c : Col) (g : Y) (X : Raw) : Raw :=
  (masksAt k c g X.1,shift k c g X.2)

noncomputable def pull (F : Fun) (c : Col) (g : Y) := fun X ↦ F (input k c g X)

theorem equivalent (F : Fun) {c : Col} {g : Y} (hg : g c = 1) (s : Ks) (v : Y) :
    mass k (pull k F c g) s v = mass k F s (shift k c g v) := by
  refine Fintype.expect_equiv (perm k hg) _ _ fun A ↦ ?_
  change F (input k c g (frame k s v A)) = F (frame k s (shift k c g v) (masksAt k c g A))
  simp only [input,frame,add,mul]

theorem line (F : Fun) {c : Col} {g : Y} (hg : g c = 1) (s : Ks) (v : Y) (b : RingK) :
    mass k F s (v + b • g) =
      mass k (pull k F c g) s (unshift k c g v + Pi.single c b) := by
  rw [equivalent k F hg,add,cancel' k hg,single]

theorem unit {F : Fun} (hu : ∀ X, |F X| ≤ 1) (c : Col) (g : Y) :
    ∀ X, |pull k F c g X| ≤ 1 := fun _ ↦ hu _

end

/-! ## A bound uniform in the phase and the size of the correction -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "RingK" => ZMod (modulus k)
local notation "Y" => Correction.Affine.Body k

local notation "Col" => Fin (count k)
local notation "W" => width k
local notation "z" => (2 : ZMod (modulus k))
local notation "Fun" => HelperEntropy.Observation k → ℝ

def Controlled (F : Fun) (c : Col) (g : Y) (d h : ℕ) :=
  ∀ t, d ≤ t → t < W → SmallMean k (pull k F c g) c t h

noncomputable def cost (h : ℕ) := 2 * ((W:ℝ) * (1/2:ℝ)^h)

theorem envelope (F : Fun) (c : Col) {d h : ℕ}
    (hm : ∀ t, d ≤ t → t < W → SmallMean k F c t h) :
    ∃ a : Ks → ℝ, (𝔼 s, a s) ≤ cost k h ∧ ∀ s, 0 ≤ a s ∧ ∀ (v : Y) (b : RingK),
      |mass k F s (v + Pi.single c (z^d * b)) - mass k F s v| ≤ a s := by
  by_cases hd : d ≤ W
  · choose u _ hu using fun (t : ℕ) s ↦ Finset.exists_max_image Finset.univ
      (fun v ↦ |coefficient k F s c t v|) Finset.univ_nonempty
    let D := Finset.Ico d W
    let f := fun t s ↦ |coefficient k F s c t (u t s)|
    refine ⟨fun s ↦ 2 * ∑ t ∈ D, f t s,?_,fun s ↦
      ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),?_⟩⟩
    · rw [← Finset.mul_expect,Finset.expect_sum_comm,cost]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hb (t : ℕ) (ht : t ∈ D) : (𝔼 s, f t s) ≤ (1/2:ℝ)^h :=
        hm t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2 (u t)
      refine (Finset.sum_le_sum hb).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
    intro v b
    exact DigitSlice.column k F s v c b hd (fun t ↦ f t s)
      (fun t _ y ↦ hu t s y (Finset.mem_univ _))
  have hz : z^W = 0 := by
    rw [show z = ↑(2:ℕ) by simp,← Nat.cast_pow,
      show 2^W = modulus k by unfold modulus; rfl,ZMod.natCast_self]
  have hh : z^d = 0 := by
    rw [← Nat.add_sub_of_le (le_of_not_ge hd),pow_add,hz,zero_mul]
  refine ⟨fun _ ↦ 0,by simp only [cost,Finset.expect_const Finset.univ_nonempty]; positivity,?_⟩
  simp [hh]

theorem direction (F : Fun) {c : Col} {g : Y} (hg : g c = 1) {d h : ℕ}
    (hm : Controlled k F c g d h) :
    ∃ a : Ks → ℝ, (𝔼 s, a s) ≤ cost k h ∧ ∀ s, 0 ≤ a s ∧ ∀ (v : Y) (b : RingK),
      |mass k F s (v + (z^d * b) • g) - mass k F s v| ≤ a s := by
  obtain ⟨a,ha,hb⟩ := envelope k (pull k F c g) c (d := d) (h := h) hm
  refine ⟨a,ha,fun s ↦ ⟨(hb s).1,?_⟩⟩
  intro v b
  have he := equivalent k F hg s (unshift k c g v)
  rw [cancel' k hg] at he
  rw [line k F hg,← he]
  exact (hb s).2 _ _

end

/-! ## A single bound for arbitrary combinations of public directions -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "RingK" => ZMod (modulus k)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)
local notation "Noise" => ProbComp.sampleIID (count k) (IntervalCover.noise k)

local notation "Col" => Fin (count k)
local notation "z" => (2 : ZMod (modulus k))
local notation "out" => PairBalance.test k
local notation "Fun" => HelperEntropy.Observation k → ℝ

variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem sum (F : Fun) (s : Ks) (w : I → Y) (a : I → ℝ)
    (hw : ∀ i, ∀ v, |mass k F s (v + w i) - mass k F s v| ≤ a i) (v : Y) (U : Finset I) :
    |mass k F s (v + ∑ i ∈ U, w i) - mass k F s v| ≤ ∑ i ∈ U, a i := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert j U hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,add_comm (w j),← add_assoc]
    exact (abs_sub_le _ _ _).trans (add_le_add (hw j _) ih)

theorem observe_eq (D : O) (s : Ks) (v : Y) :
    adj D s v = expectation Noise (fun y ↦ mass k (out D) s (v+y)) := by
  rw [IntervalDepth.response_eq]
  simp only [IntervalBits.mass,frame,PairBalance.test,NativeHints.response,add_assoc]

theorem span (D : O) (c : I → Col) (g : I → Y)
    (hg : ∀ i, g i (c i) = 1) {d h : ℕ}
    (hm : ∀ i, Controlled k (out D) (c i) (g i) d h) :
    ∃ a : Ks → ℝ, (𝔼 s, a s) ≤ (Fintype.card I:ℝ) * cost k h ∧
      ∀ s, 0 ≤ a s ∧ ∀ (v : Y) (b : I → RingK),
        |adj D s (v + ∑ i, (z^d * b i) • g i) - adj D s v| ≤ a s := by
  choose a ha hb using fun i ↦ direction k (out D) (hg i) (hm i)
  refine ⟨fun s ↦ ∑ i, a i s,?_,fun s ↦
    ⟨Finset.sum_nonneg fun i _ ↦ (hb i s).1,?_⟩⟩
  · rw [Finset.expect_sum_comm]
    exact (Finset.sum_le_sum (fun i _ ↦ ha i)).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
  intro v b
  rw [observe_eq,observe_eq]
  apply DigitSlice.expect_bound
  intro y
  rw [add_right_comm v _ y]
  exact sum k (out D) s (fun i ↦ (z^d*b i) • g i) (fun i ↦ a i s)
    (fun i v ↦ (hb i s).2 v _) (v+y) Finset.univ

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseBasis
