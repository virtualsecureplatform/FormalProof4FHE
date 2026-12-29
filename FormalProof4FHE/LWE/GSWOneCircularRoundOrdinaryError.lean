import FormalProof4FHE.LWE.GSWOneCircularRoundOrdinaryRounding

/-! # A uniform error estimate at every fixed secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundOrdinary
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativeBias (uniform_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open RoundTriangle (Report truncate report)
open Sketch (accept)

/-! ## Counting the residues where a carry can change the report -/

section

variable {q p l z y d : ℕ} [NeZero q] [NeZero p] [NeZero l] [NeZero z] [NeZero y]
local notation "P" => ZMod p
local notation "Z" => ZMod z
local notation "C" => Fin (Nat.choose d 2)
local notation "A" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Ks" => Bits d
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s

def price (D : ℕ) (x : Z) : ℝ := if x.val + D < z then 0 else 1

theorem count (D : ℕ) : (𝔼 x : Z, price D x) ≤ (D:ℝ)/z := by
  let T : Finset Z := Finset.univ.filter fun x ↦ ¬ x.val + D < z
  have ht : T.card ≤ D := by
    rw [← Finset.card_range D]
    refine Finset.card_le_card_of_injOn (fun x : Z ↦ x.val+D-z) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe,T,Finset.mem_filter] at hx
      have := x.val_lt
      simp only [Finset.mem_coe,Finset.mem_range]
      omega
    intro x hx w hw he
    simp only [Finset.mem_coe,T,Finset.mem_filter] at hx hw
    change x.val+D-z = w.val+D-z at he
    apply ZMod.val_injective
    omega
  have hv : ∑ x : Z, price D x = (T.card:ℝ) := by
    calc
      _ = ∑ _ ∈ T, (1:ℝ) := by simp only [T,Finset.sum_filter,ite_not,price]
      _ = _ := by simp
  rw [Fintype.expect_eq_sum_div_card,hv,ZMod.card]
  gcongr

omit [NeZero y] in
theorem uniform (hz : p = z*y) (s : Ks) (i : Fin d) (hi : s i = true) (a : C) (F : Z → ℝ) :
    (𝔼 M : A, F (NativeTriangle.low hz (((bits s) ᵥ* rows M) a))) = 𝔼 x, F x := by
  let g := fun M : A ↦ NativeTriangle.low hz (((bits s) ᵥ* rows M) a)
  have hh (x : Z) : (𝔼 M, F (g M + x)) = 𝔼 M, F (g M) := by
    let V₀ := NativePublic.rowMask (q := p) i (fun _ : C ↦ (x.val : P))
    refine Fintype.expect_equiv (Equiv.addRight (rows.symm V₀)) _ _ fun M ↦ ?_
    change F (g M + x) = F (g (M+rows.symm V₀))
    have he : rows (M+rows.symm V₀) = rows M + V₀ := by ext; rfl
    simp only [g,he,vecMul_add,V₀,NativePublic.row_phase,hi,ite_true,Pi.add_apply,map_add]
    simp
  calc
    _ = 𝔼 x, 𝔼 M, F (g M + x) := by
      simp only [hh,Finset.expect_const Finset.univ_nonempty,g]
    _ = 𝔼 M, 𝔼 x, F (g M + x) := Finset.expect_comm _ _ _
    _ = _ := by
      have hv (M) : (𝔼 x, F (g M + x)) = 𝔼 x, F x :=
        Fintype.expect_equiv (Equiv.addLeft (g M)) _ _ fun _ ↦ rfl
      simp only [hv,Finset.expect_const Finset.univ_nonempty]

end

/-! ## One conditional error bound before averaging keys or noise -/

section

variable {q p l z y d : ℕ} [NeZero q] [NeZero p] [NeZero l] [NeZero z] [NeZero y]
local notation "P" => ZMod p
local notation "N" => Nat.choose d 2
local notation "C" => Fin (Nat.choose d 2)
local notation "A" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "B" => Recycle.Table (Recycle.Vec q d) (Nat.choose d 2)
local notation "U" => Recycle.Table (Recycle.Vec l d) (Nat.choose d 2)
local notation "Body" => Fin (Nat.choose d 2) → ZMod q
local notation "Ks" => Bits d
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Test" => Report p y d → ProbComp Bool

def charge (z D : ℕ) (s : Ks) (M : A) (i : C) :=
  price D ((((bits s) ᵥ* rows M) i).val : ZMod z)

omit [NeZero p] in
theorem nonneg (z D : ℕ) (s : Ks) (M : A) (i : C) : 0 ≤ charge z D s M i := by
  unfold charge price
  split <;> norm_num

omit [NeZero y] in
theorem average (hz : p = z*y) (s : Ks) (D : ℕ) (hd : D < z) :
    (𝔼 M : A, ∑ i, charge z D s M i) ≤ (N:ℝ)*((D:ℝ)/z) := by
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _ : C, (D:ℝ)/z) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  by_cases he : (fun _ ↦ false) = s
  · subst s
    have hh : binaryEmbed (R := P) (fun _ : Fin d ↦ false) = 0 := by
      funext j
      simp [binaryEmbed]
    simp only [charge,hh,zero_vecMul,Pi.zero_apply,ZMod.val_zero,Nat.cast_zero,price,zero_add,
      hd,ite_true,Finset.expect_const Finset.univ_nonempty]
    positivity
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  have ht : s j = true := by cases h : s j <;> simp [h] at hj ⊢
  simp only [charge,← NativeTriangle.low_apply hz]
  rw [uniform hz s j ht i]
  exact count D

theorem point (hq : q = l*p) (hz : p = z*y) (E t : ℕ) (s : Ks) (M : A) (c : U)
    (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ E) (F : Test) :
    |accept (F (report z y t s M false)) -
      accept (F (adjust l p z y E (encode (binaryEmbed s) (NativeTriangle.place q c M) f)))| ≤
        ∑ i, charge z (widthCost d E) s M i := by
  by_cases h : ∀ i, (((bits s) ᵥ* rows M) i).val % z + widthCost d E < z
  · rw [coupling hq hz E t s M c f hf h,sub_self,abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ nonneg _ _ _ _ _
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hh : charge z (widthCost d E) s M i = 1 := by
    simp only [charge,price,ZMod.val_natCast,hi,ite_false]
  refine le_trans (b := 1) ?_ (hh.ge.trans (Finset.single_le_sum
    (f := charge z (widthCost d E) s M) (fun _ _ ↦ nonneg _ _ _ _ _) (Finset.mem_univ i)))
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ (ChosenCorrection.range _).1 |>.trans
    (ChosenCorrection.range _).2,sub_le_self _ (ChosenCorrection.range _).1 |>.trans
      (ChosenCorrection.range _).2⟩

noncomputable def fee (d E z : ℕ) := (d.choose 2 : ℝ)*((widthCost d E:ℝ)/z)

theorem at_key (hq : q = l*p) (hz : p = z*y) (E t : ℕ) (hd : widthCost d E < z)
    (s : Ks) (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ E) (F : Test) :
    |(𝔼 M : A, accept (F (report z y t s M false))) -
      (𝔼 X : B, accept (F (adjust l p z y E (encode (binaryEmbed s) X f))))| ≤ fee d E z := by
  rw [NativeTriangle.split_masks hq,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (average hz s _ hd))
  refine Finset.expect_le_expect fun M _ ↦ ?_
  rw [← Finset.expect_const (ι := U) Finset.univ_nonempty (accept (F (report z y t s M false)))]
  exact uniform_average _ _ fun c ↦ point hq hz E t s M c f hf F

end

/-! ## Exact uniformity of the public map on a uniform batch -/

section

variable {q p l z y d : ℕ} [NeZero q] [NeZero p] [NeZero l] [NeZero z] [NeZero y]
local notation "P" => ZMod p
local notation "L" => ZMod l
local notation "N" => Nat.choose d 2
local notation "C" => Fin (Nat.choose d 2)
local notation "Tri" => BatchTranscript (ZMod q) d (Nat.choose d 2)
local notation "Plan" => Report p y d
local notation "Test" => Report p y d → ProbComp Bool

omit [NeZero q] in
theorem extract (hq : q = l*p) (c : Matrix (Fin d) (Fin N) L)
    (M : Matrix (Fin d) (Fin N) P) :
    projected l p (HelperEntropy.join q c M) = M := by
  ext i j
  exact project hq _ _

theorem down (hq : q = l*p) (hz : p = z*y) (F : Plan → ℝ) :
    (𝔼 X : Tri, F (projected l p X.1,truncate (l*z) y ∘ X.2)) = 𝔼 X, F X := by
  have hh : q = l*z*y := by rw [hq,hz,mul_assoc]
  rw [← RoundTriangle.uniform hh]
  have ht (X : Report q y d) (r : C → ZMod (l*z)) :
      (projected l p (RoundTriangle.fill r X).1,
        truncate (l*z) y ∘ (RoundTriangle.fill r X).2) = (projected l p X.1,X.2) :=
    Prod.ext rfl (funext fun i ↦ project hh (r i) (X.2 i))
  simp only [ht,Finset.expect_const Finset.univ_nonempty]
  rw [NativePad.avg_prod,NativePad.avg_prod,HelperEntropy.uniform hq]
  simp only [extract hq,Finset.expect_const Finset.univ_nonempty]

theorem fair (hq : q = l*p) (hz : p = z*y) (E : ℕ) (F : Test) :
    score ($ᵗ Tri) (F ∘ adjust l p z y E) = score ($ᵗ Plan) F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Eq.trans ?_ (down (d := d) hq hz (fun X ↦ Pr[= true | F X].toReal))
  let U₀ : Tri := (0,fun _ ↦ ↑(l*(d+E)))
  refine Fintype.expect_equiv (Equiv.addRight U₀) _ _ fun X ↦ ?_
  simp only [U₀,Function.comp_def,adjust,Equiv.coe_addRight,Prod.fst_add,Prod.snd_add,
    add_zero,Pi.add_apply]

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundOrdinary
