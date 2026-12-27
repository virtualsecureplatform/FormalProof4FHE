import FormalProof4FHE.LWE.GSWOneCircularVisibleBoundsSecurity

/-! # Resampling all low mask bits before the grouped comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LowMasks
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds

open NativeBias (uniform_average)
open NativePublic (run)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open FormalProof4FHE.BlockBinary
open LatticeCrypto

/-! ## Exchanging low parts of two uniform masks -/

section

variable (k : ℕ)
local notation "Mask" => PlantedMasks.Mask k
local notation "Obs" => HelperEntropy.Observation k
local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "mag" => LatticeCrypto.centeredRepr

theorem divisor : W ∣ modulus k := by
  rw [modulus]
  exact pow_dvd_pow 2 (Nat.sub_le (scale k ^ 2) (2*scale k))

def residue := ZMod.castHom (divisor k) (ZMod W)

def low (x : R) : R := ((residue k x).val : R)

theorem keep (x : R) : residue k (low k x) = residue k x := by
  let _ : NeZero W := ⟨(Nat.two_pow_pos _).ne'⟩
  rw [low,map_natCast,ZMod.natCast_zmod_val]

theorem value (x : R) : (residue k x).val = x.val % W := by
  conv_lhs =>
    arg 1
    rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast,ZMod.val_natCast]

theorem small (x : R) : (mag (low k x)).natAbs ≤ W := by
  refine (centeredRepr_natCast_natAbs_le _).trans ?_
  rw [value]
  exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le

def word (y x : R) := x - low k x + low k y

theorem fixed (x : R) : word k x x = x := sub_add_cancel _ _

theorem known (y x : R) : low k (word k y x) = low k y := by
  have he : residue k (word k y x) = residue k y := by
    rw [word,map_add,map_sub,keep,keep,sub_self,zero_add]
  exact congrArg (fun z : ZMod W ↦ (z.val : R)) he

theorem twice (y x : R) : word k (word k x y) (word k y x) = x := by
  rw [word,known,known,word,add_sub_cancel_right,sub_add_cancel]

def paint (Z A : Mask) : Mask := fun i c ↦ word k (Z i c) (A i c)

def copy (Z : Mask) (X : Obs) : Obs := (paint k Z X.1, X.2)

def swap (X : Mask × Mask) := (paint k X.2 X.1,paint k X.1 X.2)

theorem inverse : Function.Involutive (swap k) := by
  intro X
  exact Prod.ext (funext fun _ ↦ funext fun _ ↦ twice k _ _) (funext fun _ ↦ funext fun _ ↦ twice k _ _)

theorem uniform (F : Mask → ℝ) :
    (𝔼 Z, 𝔼 A, F (paint k Z A)) = 𝔼 A, F A := by
  have hh := Fintype.expect_equiv (Function.Involutive.toPerm (swap k) (inverse k))
    (fun P ↦ F (paint k P.1 P.2)) (fun P ↦ F P.2) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at hh
  simpa only [Finset.expect_const Finset.univ_nonempty] using hh

end

/-! ## Fresh errors pay for exposing the low part of every mask entry -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "Tape" => ProbComp.sampleIID (count k) (fresh k)
local notation "mid" => NativePublic.run (fresh k)
local notation "rate" => Reduction.loss (count k) (wideRadius k) (retries k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "plug" s:arg A:arg => binaryEmbed s ᵥ* A

local notation "vol" => dimension k * (GSWOneCircular.weight k + GSWOneCircular.weight k)

noncomputable def fee := rate vol

theorem fee_small : negligible (fun i ↦ ENNReal.ofReal (fee i)) := by
  apply GSWOneCircular.Mask.Transport.Flood.loss_negligible
    (fun i ↦ dimension i * (GSWOneCircular.weight i + GSWOneCircular.weight i)) (size+size)
  intro i
  rw [Polynomial.eval_add,size_eq,mul_add,← add_mul]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_left _ _)

theorem displacement (s : Ks) (Z A : Mask) (j : Col) :
    (mag (((plug s A) - (plug s (paint k Z A))) j)).natAbs ≤ vol := by
  rw [← vecMul_sub]
  apply HelperEntropy.inner_bound
  intro i c
  have he : (A - paint k Z A) i c = low k (A i c) - low k (Z i c) := by
    change A i c - (A i c - low k (A i c) + low k (Z i c)) = _
    abel
  rw [he]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (small k _) (small k _))

noncomputable def trial (F : Raw) (A : Mask) (u : Y) :=
  Pr[= true | Tape >>= fun e ↦ F (A,u+e)].toReal

theorem formula (s : Ks) (v : Y) (F : Raw) :
    mid s (0,v) F = 𝔼 A, trial k F A ((plug s A)+v) := by
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,trial,
    Prod.mk_add_mk,add_zero,add_right_comm _ v]

theorem point (s : Ks) (v : Y) (F : Raw) (Z A : Mask) :
    |trial k F (paint k Z A) ((plug s A)+v) -
      trial k F (paint k Z A) ((plug s (paint k Z A))+v)| ≤ fee k := by
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood (wideRadius k) (retries k) vol ((plug s (paint k Z A))+v)
      ((plug s A) - (plug s (paint k Z A))) (displacement k s Z A) (fun y ↦ F (paint k Z A,y)))
  rw [add_right_comm,add_sub_cancel] at h
  exact h

theorem change (s : Ks) (v : Y) (F : Raw) :
    |(𝔼 Z, mid s (0,v) (F ∘ copy k Z)) - mid s (0,v) F| ≤ fee k := by
  simp only [formula]
  rw [← uniform k (fun A ↦ trial k F A ((plug s A)+v))]
  exact uniform_average _ _ fun Z ↦ uniform_average _ _ (point k s v F Z)

end

/-! ## An arbitrary label with all low bits supplied before a test -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "obsGap" s:arg v:arg z:arg F:arg =>
  |NativePublic.run (fresh k) s (0,v) F - NativePublic.run (fresh k) s (0,z) F|

local notation "Rows" => Finset (Fin (dimension k))
local notation "out" T:arg => NativeHints.Label k T
local notation "err" => MaskSections.error k
variable {m d b : ℕ}
local notation "chosen" T:arg a:arg s:arg => (NativeHints.record k T s, a s)
local notation "painted" F:arg Z:arg => F ∘ copy k Z
local notation "Δ" s:arg V:arg Z:arg F:arg =>
  |NativePublic.run (fresh k) s (0,V s) F - NativePublic.run (fresh k) s (0,Z s) F|

theorem two (s : Ks) (v z : Y) (F : Raw) :
    obsGap s v z F ≤ fee k + ((𝔼 A, obsGap s v z (painted F A)) + fee k) := by
  have hi := change k s v F
  rw [abs_sub_comm] at hi
  refine (abs_sub_le _ _ _).trans (add_le_add hi ?_)
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (change k s z F))
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem family (V Z : phaseOf) (F : Ks → Raw) {δ : ℝ}
    (h : ∀ A, (𝔼 s, Δ s V Z (painted (F s) A)) ≤ δ) :
    (𝔼 s, Δ s V Z (F s)) ≤ fee k + (δ + fee k) := by
  refine (Finset.expect_le_expect fun s _ ↦ two k s (V s) (Z s) (F s)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,Finset.expect_comm]
  exact add_le_add le_rfl (add_le_add (Finset.expect_le Finset.univ_nonempty fun A _ ↦ h A) le_rfl)

theorem finite (hk : 1 ≤ k) {L : Type} [Fintype L] (T : Rows) (a : Ks → L)
    (F : out T × L → Raw) (V Z : phaseOf)
    (ha : ∀ A l, MaskSections.Access k T (painted (F l) A) m d ((2:ℝ)^b)) :
    (𝔼 s, Δ s V Z (F (chosen T a s))) ≤
      fee k + (err T.card m d ((2:ℝ)^b) (Fintype.card L) + fee k) :=
  family k V Z _ fun A ↦
    MaskSections.finite k hk (by positivity) T a (fun l ↦ painted (F l) A) (ha A) V Z

end

end FormalProof4FHE.LWE.GSWOneCircular.LowMasks
