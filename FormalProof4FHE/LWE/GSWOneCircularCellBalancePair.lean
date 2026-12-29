import FormalProof4FHE.LWE.GSWOneCircularPairSupplySecurity

/-! # Averaging opposite mask shifts at the two endpoints -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CellBalance
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalDepth (observe)
open NativeParity (offset)
open PairDirections (used)
open PairDirections (line accept)

/-! ## Averaging mask translations at a fixed secret -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "Tr" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "V" => Fin (dimension k) → ZMod (modulus k)

theorem close {X : Type} [Fintype X] (μ : ProbComp X) {f t : X → ℝ} {ε : ℝ}
    (h : ∀ x, |f x - t x| ≤ ε) : |expectation μ f - expectation μ t| ≤ ε := by
  have le {a b : X → ℝ} (ht : ∀ x, a x - b x ≤ ε) :
      expectation μ a - expectation μ b ≤ ε := by
    rw [sub_le_iff_le_add,← expectation_const μ ε,← expectation_add]
    exact Span.mono_E μ fun x ↦ sub_le_iff_le_add.mp (ht x)
  exact abs_sub_le_iff.mpr ⟨le (fun x ↦ (abs_sub_le_iff.mp (h x)).1),
    le (fun x ↦ (abs_sub_le_iff.mp (h x)).2)⟩

theorem commute {X α : Type} [Fintype X] [Fintype α] (μ : ProbComp X) (f : X → α → ℝ) :
    (expectation μ fun y ↦ 𝔼 i, f y i) = 𝔼 i, expectation μ fun y ↦ f y i := by
  simp only [expectation,Fintype.expect_eq_sum_div_card,← mul_div_assoc,← Finset.sum_div,
    Finset.mul_sum]
  rw [Finset.sum_comm]

theorem translate (D : offer) (s : Ks) (v : Y) (U : Tr) :
    (expectation (Tangent.Twin.fixed µ M s) fun X ↦ accept k D (X + (0,v) + U)) =
      observe k µ D s (v + offset s U) := by
  have hz : offset s (((0,v) : Tr) + U) = v + offset s U := by
    simp only [offset,Prod.snd_add,Prod.fst_add,zero_add,add_sub_assoc]
  rw [← hz,IntervalDepth.observe,← NativeParity.offset_run]
  unfold NativePublic.run score
  rw [PartialSearch.event]
  simp only [add_assoc]
  rfl

variable {α : Type} [Fintype α] [Nonempty α]

theorem average (D : offer) (s : Ks) (v : Y) (U : α → Tr) {u : Y} (h : ∀ i, offset s (U i) = u) :
    (expectation (Tangent.Twin.fixed µ M s) fun X ↦ 𝔼 i, accept k D (X + (0,v) + U i)) =
      observe k µ D s (v + u) := by
  rw [commute]
  simp only [translate,h,Finset.expect_const Finset.univ_nonempty]

def Stable (D : offer) (s : Ks) (u : Y) (ε : ℝ) :=
  ∀ v, |observe k µ D s (v + u) - observe k µ D s v| ≤ ε

def Matches (D : offer) (U V' : α → Tr) (ε : ℝ) :=
  ∀ X : Tr, |(𝔼 i, accept k D (X + U i)) - (𝔼 i, accept k D (X + V' i))| ≤ ε

theorem stable {D : offer} {s : Ks} {u v : Y} {U V' : α → Tr} {ε : ℝ}
    (hu : ∀ i, offset s (U i) = u) (hv : ∀ i, offset s (V' i) = v)
    (h : Matches k D U V' ε) :
    Stable k D s (u-v) ε := by
  intro z
  rw [show z+(u-v) = (z-v)+u by abel]
  have hh := close (Tangent.Twin.fixed µ M s)
    (f := fun X ↦ 𝔼 i, accept k D (X + (0,z-v) + U i))
    (t := fun X ↦ 𝔼 i, accept k D (X + (0,z-v) + V' i))
    (fun X ↦ h (X+(0,z-v)))
  rwa [average k D s _ _ hu,average k D s _ _ hv,sub_add_cancel] at hh

end

/-! ## Comparing two averages over opposite translations of the endpoint rows -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Tr" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)

def step (u : Y) (i : I) (r : R) : Tr := line k (Pi.single i (-r)) 0 u

theorem phase (u : Y) (i : I) (r : R) (s : Ks) (hs : s i = true) :
    offset s (step k u i r) = r • u := by
  rw [step,PairDirections.signal,dotProduct_single]
  simp [binaryEmbed,hs]

theorem add (u : Y) (i : I) (r t : R) :
    step k u i (r+t) = step k u i r + step k u i t := by
  refine Prod.ext ?_ ?_
  · ext j c
    by_cases hj : j = i
    · subst j
      simp [step,line,add_mul,add_comm]
    simp [step,line,Pi.single_eq_of_ne hj]
  simp [step,line]

theorem offset_add (s : Ks) (X Z : Tr) : offset s (X+Z) = offset s X + offset s Z := by
  simp only [offset,Prod.fst_add,Prod.snd_add,vecMul_add]
  abel

def pair (u : Y) (i j : I) (r : R) := step k u i r + step k u j (-r)

def Balanced (D : offer) (i j : I) (u : Y) (ε : ℝ) :=
  Matches k D (fun r ↦ pair k u i j r + step k u i 1) (pair k u i j) ε

theorem step_eq {D : offer} {i j : I} {u : Y} {s : Ks} {ε : ℝ}
    (h : Balanced k D i j u ε) (hi : s i = true) (hj : s j = true) :
    Stable k D s u ε := by
  have hp (r : R) : offset s (pair k u i j r) = 0 := by
    rw [pair,offset_add,phase k _ _ _ s hi,phase k _ _ _ s hj,neg_smul,add_neg_cancel]
  have hh (r : R) : offset s (pair k u i j r + step k u i 1) = u := by
    rw [offset_add,hp,phase k _ _ _ s hi,one_smul,zero_add]
  simpa only [sub_zero] using stable k hh hp h

/-- A mixed difference. Only one step on i is used, while the displacement
on j runs over all multiples. -/
def Cross (D : offer) (i j : I) (u : Y) (ε : ℝ) :=
  ∀ X : Tr, ∀ t : R,
    |(accept k D (X + step k u j t + step k u i 1) - accept k D (X + step k u j t)) -
      (accept k D (X + step k u i 1) - accept k D X)| ≤ ε

theorem cross {D : offer} {i j : I} {u : Y} {ε : ℝ}
    (h : Cross k D i j u ε) : Balanced k D i j u ε := by
  intro X
  have hc : (𝔼 r : R, (accept k D (X + step k u i r + step k u i 1) -
      accept k D (X + step k u i r))) = 0 := by
    rw [Finset.expect_sub_distrib,sub_eq_zero]
    refine Fintype.expect_equiv (Equiv.addRight 1) _ _ fun r ↦ ?_
    simp only [Equiv.coe_addRight,add,add_assoc]
  rw [← Finset.expect_sub_distrib,← sub_zero (𝔼 r, _),← hc,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun r _ ↦ ?_)
  simpa only [pair,add_assoc] using h (X + step k u i r) (-r)

end

end FormalProof4FHE.LWE.GSWOneCircular.CellBalance
