import FormalProof4FHE.LWE.GSWOneCircularPairDirectionsLine

/-! # Using one direction and one bit condition per ordered pair -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairDirections
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open PrecisionBudget (span)
open GroupGraph (cell)

/-! ## One direction and one bit condition per ordered pair -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "L" => PrecisionBudget.span k
local notation "m" => amount k
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Labels" => Fin (dimension k) × Fin (dimension k) → Finset (Fin (dimension k))
local notation "Coord" => Fin (dimension k) × Fin (dimension k) → Fin (dimension k)

def Direction (D : offer) (E : Equiv.Perm (Ks)) (p : pairs) (j : I) :=
  ∃ (a : V) (b : R),
    Function.Periodic (accept k D) (line k a b (cell k p.1 p.2)) ∧
    ∀ s : Ks, E s j = true → IsUnit (b - binaryEmbed s ⬝ᵥ a)

theorem mask (D : offer) (p : pairs) (j : I)
    (hp : Function.Periodic (accept k D) (line k (Pi.single j 1) 0 (cell k p.1 p.2))) :
    Direction k D (Equiv.refl _) p j := by
  refine ⟨_,_,hp,fun s hs ↦ ?_⟩
  change s j = true at hs
  simp [dotProduct_single,binaryEmbed,hs]

theorem body (D : offer) (E : Equiv.Perm (Ks)) (p : pairs) (j : I)
    (hp : Function.Periodic (accept k D) (0,cell k p.1 p.2)) :
    Direction k D E p j := by
  refine ⟨0,1,?_,fun _ _ ↦ by simp⟩
  have he : line k 0 1 (cell k p.1 p.2) = (0,cell k p.1 p.2) := by
    ext <;> simp [line]
  rwa [he]

def labels (a : Coord) : Labels := fun p ↦ {a p}

theorem control {D : offer} {E : Equiv.Perm (Ks)} {p : pairs} {a : Coord}
    (hd : Direction k D E p (a p)) : Controls k D E (labels k a) p := by
  obtain ⟨u,b,h,hb⟩ := hd
  exact fun s hs ↦ unit k h (hb s (hs (a p) (Finset.mem_singleton_self _)))

theorem few (a : Coord) (A : Rows) : (used k (labels k a) A).card ≤ A.card^2 := by
  simpa only [mul_one] using size k (labels k a) A (b := 1) (fun _ _ ↦ by simp [labels])

def Supply (a : Coord) :=
  ∀ U : Rows, U.card ≤ K^2*L → ∃ T : Finset Rows, T.Nonempty ∧
    SparseSigns.Room k T (SparseSigns.half k) 1 ∧
    ∀ A ∈ T, ∀ p ∈ edges k A, a p ∉ U

theorem ready {D : offer} {E : Equiv.Perm (Ks)} {a : Coord} (hm : m^2 ≤ L)
    (ha : Supply k a) (hd : ∀ p : pairs, p.1 ≠ p.2 → Direction k D E p (a p)) :
    Ready k D E (labels k a) := by
  intro U hu
  obtain ⟨T,ht,hr,hg⟩ := ha U hu
  refine ⟨T,_,ht,hr,fun A hA ↦ ⟨?_,?_,?_⟩⟩
  · apply Finset.disjoint_left.mpr
    intro i hi
    obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp hi
    rw [show i = a p from Finset.mem_singleton.mp he]
    exact hg A hA p hp
  · refine (few k a A).trans ?_
    rw [hr.1 A hA,SparseSigns.twice]
    exact hm
  exact fun p hp ↦ control k (hd p (Finset.mem_filter.mp hp).2)

end

theorem squares : ∀ᶠ i in atTop, (amount i)^2 ≤ span i := by
  filter_upwards [FreeSet.growing.eventually
    (eventually_polynomial_lt ((128 * Polynomial.X^3)^2)),
      FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  have hh : span i ≠ 0 := by
    intro h
    simp [FreeSet.rounds,h] at hr
  refine le_trans ?_ (Nat.pow_log_le_self 2 hh)
  simpa only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X]
    using! hi.le

/-! ## Security from joint periods on the response cells -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "K" => (k+1)
local notation "L" => PrecisionBudget.span k
local notation "m" => amount k
local notation "Rows" => Finset (Fin (dimension k))
local notation "sets" => PositiveSet.sets k
local notation "pairs" => Fin (dimension k) × Fin (dimension k)
local notation "Coord" => Fin (dimension k) × Fin (dimension k) → Fin (dimension k)

def Covered (D : offer) :=
  ∃ (E : Equiv.Perm (Ks)) (a : Coord), Supply k a ∧
    ∀ p : pairs, p.1 ≠ p.2 → Direction k D E p (a p)

theorem half_size (hk : FreeSet.Ready k) (hs : 4*m ≤ L) (hm : 0 < m)
    (T : Finset Rows) (ht : T ⊆ sets) (hh : (sets).card ≤ 2*T.card) :
    SparseSigns.Room k T (SparseSigns.half k) 1 := by
  have hw : 2 ≤ K^m := by
    refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos k) (show 1 ≤ m from hm))
    rw [pow_one]
    have := hk.1
    omega
  obtain ⟨hf,hc⟩ := SparseSigns.budget k hk hs hw
  refine ⟨fun A ha ↦ hf A (ht ha),?_⟩
  rw [mul_one]
  have he := hc.trans hh
  rw [mul_comm _ 2,mul_assoc 2,mul_assoc 2] at he
  exact Nat.le_of_mul_le_mul_left he (by decide)

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ E C, Ready i (F i) E C) : DigitSlice.Secure noise F := by
  refine DisjointHits.exact_fit hl P F hf ?_
  filter_upwards [h] with i hi
  obtain ⟨E,C,ht⟩ := hi
  exact ⟨E,fits i ht⟩

theorem directions (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Covered i (F i)) : DigitSlice.Secure noise F := by
  refine secure hl P F hf ?_
  filter_upwards [h,squares] with i hi hm
  obtain ⟨E,a,ha,hd⟩ := hi
  exact ⟨E,_,ready i hm ha hd⟩

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
      ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
        (∀ᶠ i in atTop, Covered i (F i)) → DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,directions hl⟩

end FormalProof4FHE.LWE.GSWOneCircular.PairDirections
