import FormalProof4FHE.LWE.GSWOneCircularSmudgedRowError

/-! # Loss on the actual sequence of refresh calls -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RefreshTrace
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open BinaryGate (fail)

open RefreshStep (Near liftBit prepare step run)

open SmudgedRow (moved penalty Sound)

/-! ## The state before a call depends only on previous calls -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "step₀" => 2^(width (FreeSet.index k)-3)
local notation "Ω" => ZMod (2^(width (FreeSet.index k)-3))
local notation "UnitOp" => ((Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))) → ((Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k)))

/-- Calls execute in descending order. Stop just before call i. -/
def prior (F : ℕ → UnitOp) (i : ℕ) : ℕ → Row → Row
  | 0,Y => Y
  | r+1,Y => if i < r then prior F i r (step step₀ (F r) Y) else Y

theorem same {F H : ℕ → UnitOp} {i r : ℕ}
    (he : ∀ j, i < j → j < r → F j = H j) (Y : Row) :
    prior k F i r Y = prior k H i r Y := by
  induction r generalizing Y with
  | zero => rfl
  | succ r ih =>
    by_cases hi : i < r
    · rw [prior,prior,ite_eq_left hi,ite_eq_left hi,he r hi (Nat.lt_succ_self r)]
      exact ih (fun j hj hu ↦ he j hj (Nat.lt_succ_of_lt hu)) _
    rw [prior,prior,ite_eq_right hi,ite_eq_right hi]

def calls (G : UnitOp) (V : ℕ → Row) (U : ℕ → Ω) (i : ℕ) := G ∘ moved k (V i) (U i)

def query (G : UnitOp) (V : ℕ → Row) (U : ℕ → Ω) (Y : Row) (r i : ℕ) :=
  moved k (V i) (U i) (prepare step₀ (prior k (calls k G V U) i r Y))

theorem before {G : UnitOp} {V V' : ℕ → Row} {U U' : ℕ → Ω} {i r : ℕ} (Y : Row)
    (hv : ∀ j, i < j → j < r → V j = V' j)
    (hu : ∀ j, i < j → j < r → U j = U' j) :
    prior k (calls k G V U) i r Y = prior k (calls k G V' U') i r Y := by
  refine same k (fun j hj h ↦ ?_) Y
  rw [calls,calls,hv j hj h,hu j hj h]

theorem first (G : UnitOp) (V : ℕ → Row) (U : ℕ → Ω) (Y : Row) (r : ℕ) :
    query k G V U Y (r+1) r = moved k (V r) (U r) (prepare step₀ Y) := by
  simp [query,prior]

theorem later (G : UnitOp) (V : ℕ → Row) (U : ℕ → Ω) (Y : Row) {i r : ℕ}
    (hi : i < r) : query k G V U Y (r+1) i =
      query k G V U (step step₀ (calls k G V U r) Y) r i := by
  simp [query,prior,hi]

end

/-! ## Pointwise loss on the sequence of actual calls -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "E₀" => WideCenter.radius k
local notation "step₀" => 2^(width (FreeSet.index k)-3)
local notation "Ω" => ZMod (2^(width (FreeSet.index k)-3))
local notation "UnitOp" => ((Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))) → ((Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k)))

theorem repeated (hr : SmudgedRow.Ready k) {s : Ks} {G : UnitOp} {V : ℕ → Row} {U : ℕ → Ω}
    {Y : Row} {x r : ℕ} (hx : 2^r*x ≤ 4*step₀) (hy : Near s Y ↑(2^r*x : ℕ) (4*E₀))
    (hv : ∀ i < r, Near s (V i) 0 B)
    (hg : ∀ i < r, Sound k s G (query k G V U Y r i)) :
    Near s (run step₀ (calls k G V U) r Y) (x:R) (4*E₀) := by
  induction r generalizing Y with
  | zero => simpa only [pow_zero,one_mul,run] using hy
  | succ r ih =>
    rw [pow_succ',mul_assoc] at hx hy
    rw [Nat.cast_mul,Nat.cast_ofNat] at hy
    have hh := hg r (Nat.lt_succ_self r)
    rw [first] at hh
    rw [run]
    refine ih (by omega) (SmudgedRow.correct k hr (by omega) hy (hv r (Nat.lt_succ_self r))
      G (U r) hh) (fun i hi ↦ hv i (Nat.lt_succ_of_lt hi)) ?_
    intro i hi
    rw [← later k G V U Y hi]
    exact hg i (Nat.lt_succ_of_lt hi)

theorem correct (hr : SmudgedRow.Ready k) {s : Ks} {G : UnitOp} {V : ℕ → Row} {U : ℕ → Ω}
    {Y : Row} {x : Bool} (hy : Near s Y (liftBit p x) B)
    (hv : ∀ i < t, Near s (V i) 0 B)
    (hg : ∀ i < t, Sound k s G (query k G V U Y t i)) :
    BinaryGate.Correct k s (run step₀ (calls k G V U) t Y) (BitScale.result k x) := by
  obtain ⟨h₁,h₂⟩ := RefreshStep.scaled k hr.toReady x
  rw [← h₂] at hy
  have hin : Near s Y ↑(2^t*RefreshStep.weight k x : ℕ) (4*E₀) := Nat.le_trans hy hr.input
  have hh := repeated k hr h₁ hin hv hg
  rw [RefreshStep.weight_cast] at hh
  exact (Nat.add_le_add_left hh B).trans hr.output

theorem loss (hr : SmudgedRow.Ready k) {s : Ks} (G : UnitOp) (V : ℕ → Row) (U : ℕ → Ω)
    {Y : Row} {x : Bool} (hy : Near s Y (liftBit p x) B)
    (hv : ∀ i < t, Near s (V i) 0 B) :
    fail k s (run step₀ (calls k G V U) t Y) (BitScale.result k x) ≤
      ∑ i : Fin t, penalty k s G (query k G V U Y t i.val) := by
  have hp (i : Fin t) := SmudgedRow.nonneg k s G (query k G V U Y t i.val)
  by_cases h : ∀ i < t, Sound k s G (query k G V U Y t i)
  · rw [fail,ite_eq_left (correct k hr hy hv h)]
    exact Finset.sum_nonneg fun i _ ↦ hp i
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ ⟨i,hi⟩))
  simp only [penalty,he,↓reduceIte,fail]
  split <;> norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.RefreshTrace
