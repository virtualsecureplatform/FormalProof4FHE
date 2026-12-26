import FormalProof4FHE.LWE.GSWOneCircularNativeReserveRelease

/-! # How many additional hint bits suffice for the stored test -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeReserve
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

open NativePad (length base hint test rate Test Efficient)
open NativeUnit (unitAt)
open LeftoverHash (binarySubsetSum)
open NativeDouble (free same label response table)
open NativeHints (reserve)
open NativeBias (uniform_average)
open Mini.Remix (atRoot smaller)

variable (k : ℕ)
local notation "N" => dimension k
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "offer" => ViewObserver k
local notation "Sets" => Finset (Fin (dimension k))

attribute [local instance] NativeFlip.dim_ne

/-- A sufficient number of withheld digits, including the target. -/
def need (b : ℕ) :=
  let a := reserve k + b
  2 * a + 2 * k + Nat.sqrt (4 * a * k) + 1

theorem enough_ge {b r : ℕ} (hr : need k b ≤ r) : Enough k b r := by
  let a := reserve k + b
  change 2 * a + 2 * k + Nat.sqrt (4 * a * k) + 1 ≤ r at hr
  change 2 * a ≤ r ∧ 2 * r * k ≤ (r - 2 * a)^2
  refine ⟨by omega,?_⟩
  let x := r - (2 * a + 2 * k)
  have hx : Nat.sqrt (4 * a * k) < x := by unfold x; omega
  have hh := Nat.sqrt_lt'.mp hx
  have he : r - 2 * a = 2 * k + x := by unfold x; omega
  have ht : r = 2 * a + 2 * k + x := by unfold x; omega
  rw [he,ht]
  nlinarith

theorem need_bound (b : ℕ) : need k b ≤ 3 * (reserve k + b + k) + 1 := by
  have hs : Nat.sqrt (4 * (reserve k + b) * k) < reserve k + b + k + 1 := by
    rw [Nat.sqrt_lt']
    zify
    nlinarith [sq_nonneg ((reserve k:ℤ) + b - k)]
  simp only [need]
  omega

theorem fraction (c : ℕ) : ∀ᶠ i in atTop, c * need i 1 ≤ dimension i := by
  filter_upwards [NativeHints.room (c*7)] with i hi
  have hv : i + 1 ≤ reserve i := by unfold reserve; omega
  have hn : need i 1 ≤ 7 * reserve i := by have := need_bound i 1; omega
  refine (Nat.mul_le_mul_left c hn).trans ?_
  rw [← mul_assoc,dim_formula]
  omega

def first (b : ℕ) : Sets :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (need k b) N))

theorem first_size : ∀ᶠ i in atTop, (first i 1).card = need i 1 := by
  filter_upwards [fraction 1] with i hi
  rw [first,Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left (by simpa using hi)]

/-- Use the same hidden random target and the same public conversion
as the stored bit game. The only extra step sets U's low bits to one. -/
def stored (U : Select k) (d : offer) : ProbComp Bool := do
  let i ← $ᵗ Fin N
  game k (fun _ ↦ i) (release k U (test k d))

theorem stored_position (U : Select k) (d : offer) :
    ∃ i : Fin N, |Pr[= true | stored k U d].toReal - 1/2| ≤
      |Pr[= true | game k (fun _ ↦ i) (release k U (test k d))].toReal - 1/2| := by
  let f := fun i : Fin N ↦
    |Pr[= true | game k (fun _ ↦ i) (release k U (test k d))].toReal - 1/2|
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨i,?_⟩
  rw [stored,BlockBinary.probOutput_bind_uniform_fintype_toReal,← Fintype.expect_eq_sum_div_card,
    ← Finset.expect_const (ι := Fin N) Finset.univ_nonempty (1/2:ℝ),← Finset.expect_sub_distrib]
  rw [Finset.expect_const Finset.univ_nonempty]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun j _ ↦ hi j (Finset.mem_univ _))

def Hidden (U : ∀ i, Select i) :=
  ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
    negligible (fun i ↦ ENNReal.ofReal |Pr[= true | stored i (U i) (d i)].toReal - 1/2|)

theorem stored_secure (hl : Hard dimension) (U : ∀ i, Select i)
    (hu : ∀ᶠ i in atTop, ∀ C, need i 1 ≤ (U i C).card) : Hidden U := by
  intro P d hd
  choose j hj using fun i ↦ stored_position i (U i) (d i)
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hj i))
    (release_secure hl _ (fun i _ ↦ j i) U _ (NativePad.test_efficient P d hd) ?_)
  filter_upwards [hu] with i hi
  intro C
  exact enough_ge i ((hi C).trans (Finset.card_le_card (Finset.subset_insert _ _)))

theorem first_secure (hl : Hard dimension) : Hidden (fun i _ ↦ first i 1) :=
  stored_secure hl _ (first_size.mono fun _ h _ ↦ h.ge)

theorem empty_game (d : offer) (i : Fin N) :
    game k (fun _ ↦ i) (release k (fun _ ↦ ∅) (test k d)) =
      NativeBit.game k (NativeBit.fixed k d i) := by
  have hr : release k (fun _ ↦ ∅) (test k d) = test k d := by
    have he (h : V) : erase k ∅ h = h := by funext j; simp [erase]
    funext x
    simp [release,he]
  rw [hr]
  simp only [game,NativeDouble.sample,NativeBit.game,NativeBit.fixed,bind_assoc,
    LawfulMonad.pure_bind,id_eq]
  congr 1
  funext s
  congr 1
  funext t
  congr 1
  funext C
  by_cases h : NativeBit.even k i (hint k C t s)
  · simp only [check,query,NativeBit.check,NativeBit.query,ite_eq_left h]
  simp only [check,query,NativeBit.check,NativeBit.query,ite_eq_right h,
    map_eq_bind_pure_comp,bind_assoc]

theorem empty_stored (d : offer) :
    stored k (fun _ ↦ ∅) d = NativeBit.single k d := by
  simp only [stored,NativeBit.single,empty_game]

theorem circular_iff (hl : Hard dimension) :
    Circular ↔ Hidden (fun _ _ ↦ ∅) := by
  unfold Hidden
  simp only [empty_stored]
  exact NativeBit.circular_iff_single hl

end FormalProof4FHE.LWE.GSWOneCircular.NativeReserve
