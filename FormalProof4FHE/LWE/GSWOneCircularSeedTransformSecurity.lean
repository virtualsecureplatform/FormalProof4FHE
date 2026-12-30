import FormalProof4FHE.LWE.GSWOneCircularSeedTransformLow

/-! # A transformation of one ordinary table with frequent validity -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedTransform
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open Recycle (encode rows)
open FreeSet (aux rounds)

open UniversalShuffle (price reference maskError)
open IntervalOrdinary (ordinary)

/-! ## Preserving both seed estimates under an adaptive table transformation -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => IntervalTriangle.Table k
local notation "R₀" => rounds k
local notation "fee" => (count k : ℝ) * (1/2:ℝ)^(width (FreeSet.index k))
local notation "unif" => ($ᵗ IntervalTriangle.Table k)

def Joint (Z : Tr → Tr) :=
  ∃ (J : Type) (_ : Fintype J) (e : J → Equiv.Perm Tr) (pick : Tr → J),
    Fintype.card J ≤ 2^SeedMenu.bits k ∧ ∀ X, Both k (Z X) (e (pick X) X)

def Masks (Z : Tr → Tr) :=
  ∃ (J : Type) (_ : Fintype J) (e : J → Equiv.Perm As) (pick : Tr → J),
    Fintype.card J ≤ 2^SeedMenu.bits k ∧ ∀ X, Same k (Z X).1 (e (pick X) X.1)

theorem joint (hr : 3 ≤ R₀) {Z : Tr → Tr} (h : Joint k Z) :
    reference k (Z <$> unif) ≤ fee := by
  obtain ⟨J,hJ,e,u,hc,he⟩ := h
  rw [reference,expectation_map,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine le_trans ?_ (RecycleVariance.moved _ e u (UniversalShuffle.ideal_mass k)
    (SeedMenu.space k hr hc))
  exact (Finset.expect_congr rfl fun X _ ↦ joint_price k (he X)).le

theorem bind {V U : Type} [Fintype V] [Fintype U] (X : ProbComp V)
    (Y : V → ProbComp U) (f : U → ℝ) :
    expectation (X >>= Y) f = expectation X (fun x ↦ expectation (Y x) f) := by
  rw [expectation_bind]
  rfl

theorem marginal (f : As → ℝ) :
    (expectation (ordinary k) fun X ↦ f X.1) = 𝔼 A, f A := by
  simp only [IntervalOrdinary.ordinary,PackedTriangle.source,SeedTransform.bind,expectation_pure,
    encode,Recycle.batch,expectation_const]
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv rows _ _ fun _ ↦ rfl

theorem mask (hr : 3 ≤ R₀) {Z : Tr → Tr} (h : Masks k Z) :
    price k (Z <$> ordinary k) ≤ fee := by
  obtain ⟨J,hJ,e,u,hc,he⟩ := h
  let _ : Nonempty J := ⟨u 0⟩
  choose sel _ hh using fun A ↦ Finset.exists_max_image Finset.univ
    (fun j ↦ maskError k (e j A)) Finset.univ_nonempty
  rw [UniversalShuffle.price,expectation_map]
  refine le_trans ?_ (RecycleVariance.moved _ e sel (UniversalShuffle.mask_mass k)
    (SeedMenu.mask_space k hr hc))
  rw [← marginal k]
  exact UniversalShuffle.integrate _ fun X ↦
    (mask_price k (he X)).le.trans (hh X.1 (u X) (Finset.mem_univ _))

end

/-! ## A sufficient transformation of a single ordinary binary LWE table -/

section

open UniversalShuffle (Laws Pair Frequent Close)
open IntervalTriangle (Table signals)
local notation "regular" => OuterLWE.Secure FreeSet.index aux

abbrev Maps := ∀ i, IntervalTriangle.Table i → IntervalTriangle.Table i
variable (Z : Maps)

def real : Laws := fun i ↦ Z i <$> IntervalOrdinary.ordinary i
def uniform : Laws := fun i ↦ Z i <$> ($ᵗ IntervalTriangle.Table i)

def Built (C : Polynomial ℕ) := ∀ i, Builds (signals i) (pull (Z i) (signals i)) (C.eval i)

def Admissible := ∀ᶠ i in atTop, Masks i (Z i) ∧ Joint i (Z i)

theorem compose {C : Polynomial ℕ} (hb : Built Z C) (P : Polynomial ℕ)
    (F : IntervalOrdinary.Readers) (hf : IntervalOrdinary.Efficient P F) :
    IntervalOrdinary.Efficient (C+P) (fun i ↦ F i ∘ Z i) := by
  intro i
  rw [Polynomial.eval_add]
  exact NativeCoupled.compose _ (hb i) (hf i)

theorem close (hl : regular) {C : Polynomial ℕ} (hb : Built Z C) :
    Close (real Z) (uniform Z) := by
  intro P F hf
  have he := IntervalOrdinary.secure hl _ _ (compose Z hb P F hf)
  simpa only [UniversalShuffle.diff,real,uniform,IntervalOrdinary.bias,score,
    map_eq_bind_pure_comp,bind_assoc,Function.comp_def,LawfulMonad.pure_bind] using he

theorem pair (hs : Admissible Z) (hh : Frequent (real Z)) : Pair (real Z) (uniform Z) := by
  refine ⟨hh,negligible_of_eventuallyLE ?_ SeedMenu.price_small,
    negligible_of_eventuallyLE ?_ SeedMenu.price_small⟩
  · filter_upwards [SeedMenu.ready,hs] with i hi he
    exact ENNReal.ofReal_le_ofReal (mask i hi.1 he.1)
  filter_upwards [SeedMenu.ready,hs] with i hi he
  exact ENNReal.ofReal_le_ofReal (joint i hi.1 he.2)

theorem family (hl : regular) {C : Polynomial ℕ} (hb : Built Z C)
    (hs : Admissible Z) (hh : Frequent (real Z)) :
    Operational.Reusable noise ∧ Full :=
  UniversalShuffle.family _ _ hl (pair Z hs hh) (close Z hl hb)

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedTransform
