import FormalProof4FHE.LWE.GSWOneCircularFirstStableTests

/-! # Security when the first stable block keeps its priority -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstStable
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

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open NativeHints (address internal)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product at_level product)
open NativeSketch (charge residual)
open LabelledBlock (phase translate)

open NativeHints (expose)
open CommonPhase (Signed Term)

open FreshBlockMean (shift)
open StoredAccess (translated)

open RepeatedTests (mean Approx)
open RepeatedTests (every both trial)
open StableMeans (Unchanged Separated perfect)

/-! ## Stability under translations of the first selected block -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {n : ℕ} (H : Fin n → Finset (Fin (dimension k)))

local notation "succeeds" i:arg A:arg y:arg => Unchanged k (H i) D A y
local notation "chance" i:arg A:arg y:arg => mean k (H i) D A y

/-- A block must preserve acceptance at every positive input.
Moving the first such block must preserve its priority. -/
def Conditions (m : ℕ) :=
  (∀ A y, response k D A y ≠ 0 →
    (∃ i, succeeds i A y) ∧
    ∀ i, succeeds i A y ∨ 1 ≤ (m:ℝ)*(1-chance i A y)) ∧
  ∀ i A y v, First k D H i A y → First k D H i A (y + shift k (H i) v)

theorem unique (A : Mask) (y : Y) {i j : Fin n}
    (hi : First k D H i A y) (hj : First k D H j A y) : i = j :=
  le_antisymm (not_lt.mp (fun h ↦ hi.2 _ h hj.1)) (not_lt.mp (fun h ↦ hj.2 _ h hi.1))

theorem partition {m : ℕ} (h : Conditions k D H m) (A : Mask) (y : Y) :
    response k D A y = ∑ i, selected k D H i A y := by
  by_cases hp : response k D A y = 0
  · rw [hp]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right (fun hi : First k D H i A y ↦ zero_ne_one
      (hp.symm.trans (StableMeans.at_zero k _ D A y hi.1)))
  let S := StableMeans.hits k D H A y
  obtain ⟨j,hj⟩ := (h.1 A y hp).1
  have hn : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩
  let i := S.min' hn
  have hi : First k D H i A y := by
    refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hn)).2,?_⟩
    intro t ht hu
    exact (not_le.mpr ht) (Finset.min'_le S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))
  rw [Finset.sum_eq_single i]
  · exact (StableMeans.at_zero k _ D A y hi.1).trans (ite_eq_left hi).symm
  · exact fun l _ hl ↦ ite_eq_right (fun hu ↦ hl (unique k D H A y hu hi))
  simp

theorem cancel (y : Y) (v : Table) :
    y + shift k T v + shift k T (-v) = y := by
  have hz : shift k T 0 = 0 := by
    have he := FreshBlockMean.add k T 0 0
    rw [add_zero] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  rw [add_assoc,← FreshBlockMean.add,add_neg_cancel,hz,add_zero]

theorem invariant {m : ℕ} (h : Conditions k D H m) (i : Fin n)
    (A : Mask) (y : Y) (v : Table) :
    selected k D H i A (y + shift k (H i) v) = selected k D H i A y := by
  have he : First k D H i A (y + shift k (H i) v) ↔ First k D H i A y := by
    refine ⟨fun ha ↦ ?_,h.2 _ _ _ _⟩
    simpa only [cancel] using h.2 _ _ _ (-v) ha
  simp only [selected,he]

theorem resample {m : ℕ} (h : Conditions k D H m) (i : Fin n) (G : O) {δ : ℝ}
    (hg : ∀ A y, |response k G A y - selected k D H i A y| ≤ δ)
    (A : Mask) (y : Y) :
    |selected k D H i A y - mean k (H i) G A y| ≤ δ := by
  rw [abs_sub_comm,RepeatedTests.mean]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Table))
    (selected k D H i A y)]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
  simpa only [invariant k D H h] using hg A (y + shift k (H i) u)

end

/-! ## The count of stable blocks may depend on the input -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "wire" => StoredParity.Circuit.wires k
local notation "SetK" => Finset (Fin (dimension k))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {n : ℕ} (H : Fin n → Finset (Fin (dimension k)))

local notation "tiny" => (1/2:ℝ)^k

local notation "chance" i:arg A:arg y:arg => mean k (H i) D A y

theorem approximate (P : Polynomial ℕ) (hD : Mixture wire D (P.eval k))
    {d r m : ℕ} (hd : ∀ i, d ≤ (H i).card) (hr : n ≤ r) (hm : 1 ≤ m)
    (h : Conditions k D H m) :
    Approx k D d (budget (m*k*((queryPoly P).eval k+1)) r) 1 r
      (r * ((1+r)*tiny)) := by
  have hs (i : Fin n) (A : Mask) (y : Y) : Separated m (chance i A y) :=
    StableMeans.separate k (H i) D hm (fun X b hh ↦ (h.1 X b hh).2 i) A y
  choose G hg he using fun i ↦ selector k D H P hD i hs
  refine ⟨Fin n,inferInstance,H,G,fun _ ↦ 1,fun _ ↦ 1,hd,?_,fun _ ↦ le_rfl,?_,?_⟩
  · intro i
    exact IntervalCover.Circuit.Gates.Decode.budget (hg i) (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _) _)
  · simpa using hr
  intro A y
  simp only [pow_one,one_mul]
  rw [partition k D H h,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hu := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ resample k D H h i (G i) (he i) A y)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  refine hu.trans ?_
  have hx : (n:ℝ) ≤ r := Nat.cast_le.mpr hr
  gcongr

def Recognized (d m r : ℕ) :=
  ∃ (n : ℕ) (H : Fin n → SetK), (∀ i, d ≤ (H i).card) ∧ n ≤ r ∧
    1 ≤ m ∧ Conditions k D H m

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

noncomputable def cost (P L R : Polynomial ℕ) :=
  let t := L*Polynomial.X*(queryPoly P + 1)
  t + R*(t+1+1)+1

theorem cost_eval (P L R : Polynomial ℕ) (k : ℕ) :
    (cost P L R).eval k = budget (L.eval k*k*((queryPoly P).eval k+1)) (R.eval k) := by
  simp [cost,budget]

def Eligible (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ L R : Polynomial ℕ, ∀ᶠ i in atTop,
    Recognized i (D i) (d (atRoot i)) (L.eval i) (R.eval i)

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : Eligible d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨L,R,ha⟩ := h
  apply RepeatedTests.security d hd hl (cost P L R) 1 R D
    (scaled R (scaled (1+R) DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [ha] with i hi
  obtain ⟨n,H,hb,hr,hm,hs⟩ := hi
  rw [cost_eval,Polynomial.eval_one,Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,
    Nat.cast_one]
  exact approximate i _ H P (hD i) hb hr hm hs

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Eligible twoWidths D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,security twoWidths twoWidths_fits hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstStable
