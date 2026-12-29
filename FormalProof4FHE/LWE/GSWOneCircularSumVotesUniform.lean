import FormalProof4FHE.LWE.GSWOneCircularColumnSumComparison

/-! # Uniform comparison over response shifts with a common voter -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SumVotes
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalOrdinary (Readers Efficient)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open ColumnSum (reader Swing)
open SharedColumn (post)
open InPlaceTest (annihilate compatible allowance)

/-! ## Gate and noise allowances for the sum of all triangular columns -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "n" => Nat.choose (aux k) 2
local notation "N" => dimension k
local notation "S" => WideCenter.radius k
local notation "t" => WideCenter.depth k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "V" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k)/3)
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "cost" => FirstMask.price (aux k) (Nat.choose (aux k) 2) (width (FreeSet.index k))

theorem columns : n ≤ N^2 :=
  (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (IntervalTriangle.room k) _)

def votes (r : ℕ) (F : offer) : Test := reader V S t (TriangleWeak.reader k r F)

noncomputable def budget (r : ℕ) (P : Polynomial ℕ) :=
  (size^2+3) * FirstMask.budget (TriangleWeak.budget r P)

theorem efficient (r : ℕ) (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (wires k) F (P.eval k)) :
    Mixture T (votes k r F) ((budget r P).eval k) ∧
    ∀ y : Tag, Mixture T (post y (votes k r F)) ((budget r P).eval k) := by
  have hu := TriangleWeak.efficient k r P F hf
  have hh := FirstMask.bound k (TriangleWeak.budget r P)
  have hd := ColumnSum.read_size V S t hu
  have hm : cost + ((n+2)*cost + (TriangleWeak.budget r P).eval k) ≤ (budget r P).eval k := by
    unfold budget
    rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_pow,size_eq]
    refine le_trans ?_ (Nat.mul_le_mul (Nat.add_le_add_right (columns k) 3) hh)
    unfold FirstMask.gates
    nlinarith
  exact ⟨TableMoment.grow hd (by omega),
    fun y ↦ TableMoment.grow (SharedColumn.post_size y hd) hm⟩

noncomputable def charge := Reduction.loss n S t 1 + Reduction.loss n S t (n*B)

theorem price : charge k ≤ (((size^2+1 : Polynomial ℕ).eval k : ℕ) : ℝ)*SampleTest.charge k := by
  have hn := columns k
  rw [Polynomial.eval_add,Polynomial.eval_pow,size_eq,Polynomial.eval_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show ((n+1:ℕ):ℝ) ≤ ((N^2+1:ℕ):ℝ) by
    exact_mod_cast Nat.add_le_add_right hn 1) (by unfold SampleTest.charge Reduction.loss; positivity))
  simp only [charge,SampleTest.charge,Reduction.loss,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [mul_div_assoc]
  nlinarith [show 0 ≤ (n:ℝ)*(n:ℝ)*(1/(2*(S:ℝ)+1)+4*(1/2:ℝ)^t) by positivity,
    show 0 ≤ (n:ℝ)*((B:ℝ)/(2*(S:ℝ)+1)) by positivity]

theorem noise_limit (hs : (n+1)*B + 2 ≤ S) :
    B + (S*(n*B)+S) ≤ WideCenter.room k := by
  have hh : B ≤ (n+1)*B := Nat.le_mul_of_pos_left _ (by positivity)
  have hr : WideCenter.room k = S^2 := rfl
  rw [hr]
  nlinarith

end

/-! ## The column sum fits in the existing asymptotic parameter family -/

section

theorem small : negligible (fun i ↦ ENNReal.ofReal (charge i)) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (price i))
    (scaled (size^2+1) SampleTest.small)

theorem plenty : ∀ᶠ i in atTop,
    (Nat.choose (aux i) 2+1)*narrowPrecision (FreeSet.index i)+2 ≤ WideCenter.radius i := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (18*15)),
    eventually_ge_atTop 6] with i hr hi
  have hb : narrowPrecision (FreeSet.index i) ≤ (i+1)^4 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer i)) _
  have hx : 1 ≤ (i+1)^10 := by exact Nat.one_le_pow _ _ (by omega)
  have hy : 1 ≤ (i+1)^14 := by exact Nat.one_le_pow _ _ (by omega)
  have hn := columns i
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq] at hn
  calc
    _ ≤ 5*(i+1)^10 * (i+1)^4 + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul (by nlinarith) hb) _
    _ ≤ 7*(i+1)^14 := by nlinarith
    _ ≤ (i+1)*(i+1)^14 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ WideCenter.radius i := by rw [← pow_succ']; exact WideCenter.power i 15 (by omega) hr

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "J" => FreeSet.index k
local notation "n" => Nat.choose (aux k) 2
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "S" => WideCenter.radius k
local notation "t" => WideCenter.depth k
local notation "χ" => narrow (FreeSet.index k)
local notation "V" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k)/3)
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "src" => IntervalTriangle.source k
local notation "coin" => ($ᵗ IntervalTriangle.Table k)

theorem genuine (he : (n+1)*B+2 ≤ S) (hv : B ≤ v) (r : ℕ) (F : offer) :
    |score src (votes k r F) - score src (TriangleWeak.reader k r F)| ≤ allowance k r := by
  have hs : B+2 ≤ S := (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _).trans he
  have h := VoteCurve.transport (IntervalTriangle.source k) (TriangleShuffle.reader k F)
    (VoteCurve.toss (honest >>= F) (fair >>= F)) (honest >>= F) (TriangleWeak.levels k r)
    (TriangleShuffle.source k hv F)
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (le_trans (abs_sub_comm _ _).le h))
  refine ColumnSum.actual (compatible k hs) (annihilate k) S t χ B
    (narrow_support_bound J) (TriangleWeak.reader k r F) _ _ fun s e z hh hz ↦ ?_
  exact SplitCenter.ballot k F s _ (SplitCenter.fits k e z hh fun j ↦
    (Nat.add_le_add_left (hz j) _).trans (noise_limit k he)) r

theorem shifted (he : B+2 ≤ S) {y : Tag} (hy : Swing V b y) (r : ℕ) (F : offer) :
    |score src (post y (votes k r F)) - score coin (TriangleWeak.reader k r F)| ≤
      charge k + IntervalOrdinary.bias k (post y (votes k r F)) :=
  ColumnSum.ordinary (compatible k he) (annihilate k) S t χ B
    (narrow_support_bound J) y hy (TriangleWeak.reader k r F)

end

end

/-! ## Uniform control of both scores for the same polynomial voter -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "V" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k)/3)
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "src" => IntervalTriangle.source k
local notation "coin" => ($ᵗ IntervalTriangle.Table k)

noncomputable def left (r : ℕ) (F : offer) := score src (TriangleWeak.reader k r F)
noncomputable def right (r : ℕ) (F : offer) := score coin (TriangleWeak.reader k r F)
noncomputable def original (r : ℕ) (F : offer) := score src (votes k r F)

def Valid (y : Tag) := Swing V b y

def Close (r : ℕ) (F : offer) (δ : ℝ) :=
  |original k r F - left k r F| ≤ δ ∧
  ∀ y : Tag, Valid k y →
    |score src (post y (votes k r F)) - right k r F| ≤ δ

theorem maximum (r : ℕ) (F : offer) :
    ∃ z : Tag, ∀ y : Tag, IntervalOrdinary.bias k (post y (votes k r F)) ≤
      IntervalOrdinary.bias k (post z (votes k r F)) := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image (Finset.univ : Finset (Tag))
    (fun y ↦ IntervalOrdinary.bias k (post y (votes k r F))) Finset.univ_nonempty
  exact ⟨z,fun y ↦ hz y (Finset.mem_univ _)⟩

end

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (r : ℕ)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, Close i r (F i) (δ i) := by
  choose z hz using fun i ↦ maximum i r (F i)
  let G : Readers := fun i ↦ post (z i) (votes i r (F i))
  have hg : Efficient (budget r P) G := fun i ↦ (efficient i r P _ (hf i)).2 _
  let f (i : ℕ) := allowance i r
  let g' (i : ℕ) := charge i + IntervalOrdinary.bias i (G i)
  refine ⟨fun i ↦ f i + g' i,negligible_ofReal_add (InPlaceTest.allowance_small r)
    (negligible_ofReal_add small (IntervalOrdinary.secure hl _ G hg)),?_⟩
  filter_upwards [plenty,WideCenter.plenty,IntervalTriangle.enough] with i he hs hv
  have h : |original i r (F i) - left i r (F i)| ≤ f i := genuine i he hv r _
  have hp : 0 ≤ g' i := by
    unfold g' charge IntervalOrdinary.bias Reduction.loss
    positivity
  refine ⟨h.trans (le_add_of_nonneg_right hp),fun y hy ↦ ?_⟩
  exact (shifted i hs hy r _).trans ((add_le_add le_rfl (hz i y)).trans
    (le_add_of_nonneg_left ((abs_nonneg _).trans h)))

end FormalProof4FHE.LWE.GSWOneCircular.SumVotes
