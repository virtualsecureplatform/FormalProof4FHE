import FormalProof4FHE.LWE.GSWOneCircularRefreshStepAlgebra

/-! # Recoding a top bit from a same-weight refresh -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RefreshStep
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

open NativeResize (ready)
open FreeSet (aux rounds)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PrecisionBudget (span)

open PairSyndrome (halfStep)

/-! ## Parameters for iterated recoding -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)
local notation "J" => FreeSet.index k
local notation "D" => WideCenter.room k
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "E₀" => WideCenter.radius k
local notation "step₀" => 2^(width (FreeSet.index k)-3)

structure Ready : Prop where
  width_ok : 3 ≤ w
  inner : d+1+2*E₀ ≤ 4*E₀
  input : B ≤ 4*E₀
  output : B + 4*E₀ ≤ D

theorem of_bounds (hr : 3 ≤ rounds k) (hp : B+2 ≤ E₀) : Ready k := by
  have hr₀ : rounds k ≤ span k := Nat.log_le_self _ _
  have hr₁ : rounds k ≤ w :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < span k)).trans (FreeSet.below k)
  have hw : 3 ≤ w := hr.trans hr₁
  have hb : B = w*w := by
    change scale J ^ 4 = scale J ^ 2 * scale J ^ 2
    ring
  have hd : d ≤ 2*B := by
    rw [FreeSet.aux,hb,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr₁)
  have h₁ : 3 ≤ B := by rw [hb]; nlinarith
  have h₂ := Nat.mul_le_mul_left E₀ h₁
  have h₃ := WideCenter.enough k hp
  exact ⟨hw,by omega,by omega,by omega⟩

theorem ready : ∀ᶠ i in atTop, Ready i := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 3),WideCenter.plenty]
    with i hr hp using of_bounds i hr hp

theorem half_eq (x : Bool) :
    liftBit p x = if x then BitScale.half k else 0 := by
  have hw : 0 < w := by unfold width scale; positivity
  have hq : p = 2^w := by unfold modulus; rfl
  simp only [liftBit,(NativeHalf.even_of_width hq hw).2,Nat.cast_pow,
    Nat.cast_ofNat,BitScale.half]

def weight (x : Bool) : ℕ := if x then 2^(b-1) else 0

theorem weight_cast (x : Bool) : (weight k x : R) = BitScale.result k x := by
  cases x <;> simp [weight,BitScale.result,halfStep]

theorem scaled (hr : Ready k) (x : Bool) :
    2^t*weight k x ≤ 4*step₀ ∧ ↑(2^t*weight k x : ℕ) = liftBit p x := by
  have hw := hr.width_ok
  have e₁ : 2^t*(2^(b-1):ℕ) = 2^(w-1) := by
    rw [← pow_add,show t+(b-1)=w-1 by omega]
  have e₂ : (4:ℕ)*step₀ = 2^(w-1) := by
    rw [show (4:ℕ)=2^2 by decide, ← pow_add,show 2+(w-3)=w-1 by omega]
  cases x <;> simp [weight,e₁,e₂,half_eq,BitScale.half]

end

/-! ## From same-weight refresh to bit recoding -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "E₀" => WideCenter.radius k
local notation "step₀" => 2^(width (FreeSet.index k)-3)

theorem recode (hr : Ready k) {s : Ks} {F : ℕ → Row → Row}
    (hf : ∀ u < t, Preserves s (F u) step₀ (4*E₀) E₀)
    {Y : Row} {x : Bool} (hy : Near s Y (liftBit p x) B) :
    BinaryGate.Correct k s (run step₀ F t Y) (BitScale.result k x) := by
  have hw := hr.width_ok
  have hq : p = 2^w := by unfold modulus; rfl
  have evenq := (NativeHalf.even_of_width hq (by omega)).1
  obtain ⟨h₁,h₂⟩ := scaled k hr x
  rw [← h₂] at hy
  have hin : Near s Y ↑(2^t*weight k x : ℕ) (4*E₀) := Nat.le_trans hy hr.input
  have hh := repeated evenq hf hr.inner h₁ hin
  rw [weight_cast] at hh
  exact (Nat.add_le_add_left hh B).trans hr.output

end

end FormalProof4FHE.LWE.GSWOneCircular.RefreshStep
