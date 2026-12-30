import FormalProof4FHE.LWE.GSWOneCircularOneProductSecurity

/-! # Ordinary LWE security of one packed sample at the wider modulus -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProductBaseline
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open TriangleShuffle (reader)

open RadixDrift (assemble)

open OneProduct (Input Readers Efficient signals)
open NativeSpread (SmallCost)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (firstCols)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## The plain batch with all ordered pairs as sample positions -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "cost" => IntervalTriangle.cost k
local notation "d" => aux k
local notation "M" => count k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k
local notation "Z" => Fin ((aux k)*(aux k)) → ZMod (modulus (FreeSet.index k))
local notation "Data" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) (aux k * aux k)
local notation "Raw" => batch (modulus (FreeSet.index k)) (aux k) (aux k * aux k)
  (width (FreeSet.index k))
local notation "chi" => narrow (FreeSet.index k)

theorem room : L ≤ M := by
  have h := AnchoredHint.room k d (IntervalTriangle.room k)
  rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.add_mul,one_mul] at h
  by_cases hd : d = 0
  · simp [hd]
  omega

def plain : ProbComp Data := PackedTriangle.source chi (0 : Ks → Z)

theorem leading (G : Data → ProbComp Bool) {y : ℕ} (hg : Mixture Raw G y)
    {δ : ℝ} (hc : SmallCost p d M w y chi δ) :
    |score (plain k) G - score ($ᵗ Data) G| ≤ δ := by
  rw [plain,PackedOrdinary.plain,
    ← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score ($ᵗ Data) G),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  have he := IntervalOrdinary.labeled k (fun _ ↦ ()) (fun _ ↦ G ∘ firstCols (room k))
    (y := y) (fun _ ↦ by
      rw [← zero_add y]
      exact NativeCoupled.compose _ (PackedOrdinary.wires (room k)) hg) hc
  simpa only [PackedOrdinary.ordinary,PackedOrdinary.fair,Fintype.card_unit,Nat.cast_one,
    one_mul] using he

def zero : ProbComp (Input k) := RadixDrift.one p L S R (0 : Ks → ZMod Q)

noncomputable def err := Reduction.loss L S R (d+B+1)

noncomputable def gap (G : Input k → ProbComp Bool) :=
  |score (zero k) G - score ($ᵗ (Input k)) G|

theorem finite (G : Input k → ProbComp Bool) {y : ℕ} (hg : Mixture (signals k) G y)
    {δ : ℝ} (hc : SmallCost p d M w (RadixDrift.cost d (w*L)+y) chi δ) :
    gap k G ≤ err k + δ := by
  have hp : p = 2^w := by unfold modulus; rfl
  have hq : Q = p^L := rfl
  have h₁ := RadixDrift.compare hq S R chi (0 : Ks → Z)
    (narrow_support_bound (FreeSet.index k)) G
  have hz : (fun s : Ks ↦ assemble Q ((0 : Ks → Z) s)) = 0 := by
    funext s
    simp [assemble,WordPacking.number]
  rw [hz] at h₁
  have h₂ := leading k _ (RadixDrift.simulate_size hp hq S R G hg) hc
  rw [RadixDrift.uniform hq] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end

/-! ## Gate and variation bounds for each polynomial reader -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "cost" => IntervalTriangle.cost k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k

noncomputable def budget (P : Polynomial ℕ) :=
  let x := (Polynomial.X+1)^2 * (size*size)
  (size+1)*1*x*(0+0+x*(4*x+2))+P

theorem gates (P : Polynomial ℕ) :
    RadixDrift.cost d (w*L) + P.eval k ≤ (budget P).eval k := by
  have hh : d ≤ dimension k := IntervalTriangle.room k
  have hw : w ≤ width k := (IntervalTriangle.widths k).2.2
  have h : (budget P).eval k =
      RadixDrift.cost (dimension k) (width k * (dimension k * dimension k)) + P.eval k := by
    simp only [budget,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,
      Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_zero,size_eq]
    rfl
  rw [h]
  unfold RadixDrift.cost adder
  gcongr

noncomputable def premium : Polynomial ℕ :=
  size * size * (size + (Polynomial.X+1)^4 + 1 + 2)

theorem loss : err k ≤ ((premium.eval k : ℕ) : ℝ) * (1/2:ℝ)^R := by
  have hd : d ≤ dimension k := IntervalTriangle.room k
  have hb : B ≤ (k+1)^4 := Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer k)) _
  have h₁ : ((d+B+1 : ℕ) : ℝ)/(2*S+1) ≤ ((d+B+1 : ℕ) : ℝ)*(1/2:ℝ)^R := by
    rw [one_div,inv_pow,← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have he : (2 : ℝ)^R = (S : ℝ) := by
      rw [show S = 2^R from rfl,Nat.cast_pow,Nat.cast_ofNat]
    rw [he]
    linarith [Nat.cast_nonneg (α := ℝ) S]
  have h₂ : L * (d+B+1+2) ≤ premium.eval k := by
    simp only [premium,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X,size_eq]
    gcongr
  rw [err,Reduction.loss]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) (Nat.cast_nonneg L)).trans ?_
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) (by positivity)

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem small : negligible (fun i ↦ ENNReal.ofReal (err i)) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (loss i)) (scaled premium WideCenter.decay)

theorem security (hl : regular) (P : Polynomial ℕ) (G : Readers) (hg : Efficient P G) :
    negligible (fun i ↦ ENNReal.ofReal (gap i (G i))) := by
  obtain ⟨δ,_,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl (budget P)
  refine negligible_of_le ?_ (negligible_ofReal_add small hd)
  exact fun i ↦ ENNReal.ofReal_le_ofReal
    (finite i _ (hg i) (fun f hf ↦ hc i f (hf.budget (gates i P))))

end

end FormalProof4FHE.LWE.GSWOneCircular.ProductBaseline
