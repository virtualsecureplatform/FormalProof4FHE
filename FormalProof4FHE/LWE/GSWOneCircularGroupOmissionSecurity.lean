import FormalProof4FHE.LWE.GSWOneCircularGroupOmissionTrace

/-! # Adaptive records under the original stored key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupOmission
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open PrecisionBudget (span)
open FreeSet (amount)
open UniformCharge (eval)
open GroupGraph (edges)
open GroupUnion (atInput Local Decomposes)

/-! ## Projecting arbitrary adaptive records to overlapping sets -/

section
variable (k : ℕ) {n : ℕ}
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "SelectSet" => Fin (FreeSet.amount k) ↪ Fin n
local notation "Used" => Finset (Fin (dimension k) × Fin (dimension k))

def Reads (e : Grid) (F : offer) :=
  ∀ x : All, ∃ (J : Type) (_ : Fintype J) (f : J → Obs → ℝ) (r : J → Obs → Used),
    (∀ X, eval k F X = ∑ j, f j X) ∧ ∀ j, Tracks k e x (f j) (r j)

theorem single (e : Grid) (F : offer) (r : Obs → Used)
    (h : ∀ x, Tracks k e x (eval k F) r) : Reads k e F := by
  intro x
  exact ⟨Unit,inferInstance,fun _ ↦ eval k F,fun _ ↦ r,
    fun X ↦ by simp,fun _ ↦ h x⟩

theorem decompose [Nonempty (SelectSet)] (e : Grid) (F : offer) (h : Reads k e F)
    (x : All) (X : Obs) : Local (patterns k n) (atInput k F e x X) := by
  obtain ⟨J,_,f,r,he,ht⟩ := h x
  refine ⟨J × (SelectSet),inferInstance,
    fun a G ↦ part k e x (f a.1) (r a.1) a.2 (changed k e x X G),?_,?_⟩
  · intro G
    change eval k F (changed k e x X G) = _
    rw [he,Fintype.sum_prod_type]
    simp only [restore]
  rintro ⟨j,p⟩
  exact ⟨edges k p,mem k p,fun G ↦ preserve k (ht j) X G p⟩

end

/-! ## Adaptive records leaving one complete pattern unread -/

section
variable (k : ℕ) {n : ℕ}
local notation "K" => (k+1)
local notation "offer" => ViewObserver k
local notation "m" => amount k
local notation "L" => span k
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "SelectSet" => Fin (FreeSet.amount k) ↪ Fin n

theorem transfer (hk : FreeSet.Ready k) (hn : m ≤ n) {c : ℕ} (hc : n^2 ≤ c*L)
    (F : offer) (e : Grid) (h : Reads k e F) :
    Decomposes k (K^(2*c)) F := by
  have : Nonempty (SelectSet) := many k hn
  exact ⟨n,e,patterns k n,price k hk hn hc,decompose k e F h⟩

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) (c : ℕ)
    (h : ∀ᶠ i in atTop, ∃ n : ℕ, amount i ≤ n ∧ n^2 ≤ c * span i ∧
      ∃ e : Fin n × Fin (2*(i+1)^4) ↪ Fin (dimension i), Reads i e (F i)) :
    DigitSlice.Secure noise F := by
  refine GroupUnion.secure hl P ((Polynomial.X+1)^(2*c)) F hf ?_
  filter_upwards [FreeSet.ready,h] with i hi hh
  obtain ⟨n,hn,hc,e,he⟩ := hh
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact transfer i hi hn hc _ e he

def groups (k : ℕ) := Nat.sqrt (span k)

theorem plenty (a : ℕ) : ∀ᶠ i in atTop, a * amount i ≤ groups i := by
  filter_upwards [FreeSet.growing.eventually (eventually_polynomial_lt
    ((Polynomial.C a * (128 * Polynomial.X^3))^2)),
    FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  have hh : span i ≠ 0 := by
    intro h
    simp [FreeSet.rounds,h] at hr
  rw [groups,Nat.le_sqrt,← sq]
  refine le_trans ?_ (Nat.pow_log_le_self 2 hh)
  simpa only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_ofNat,
    Polynomial.eval_X] using! hi.le

theorem layout (i : ℕ) :
    Nonempty (Fin (groups i) × Fin (2*(i+1)^4) ↪ Fin (dimension i)) :=
  GroupGraph.grid i ((Nat.sqrt_le_self _).trans (Nat.log_le_self _ _))

theorem square (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ e : Fin (groups i) × Fin (2*(i+1)^4) ↪ Fin (dimension i),
      Reads i e (F i)) :
    DigitSlice.Secure noise F := by
  refine secure hl P F hf 1 ?_
  filter_upwards [plenty 1,h] with i hi hh
  refine ⟨groups i,by simpa using hi,?_,hh⟩
  rw [one_mul,sq]
  exact Nat.sqrt_le _

end FormalProof4FHE.LWE.GSWOneCircular.GroupOmission
