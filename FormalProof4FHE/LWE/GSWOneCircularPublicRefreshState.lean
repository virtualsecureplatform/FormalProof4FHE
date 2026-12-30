import FormalProof4FHE.LWE.GSWOneCircularRefreshStepSecurity

/-! # Recoding a bit using ordinary public helper rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PublicRefresh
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

open Recycle (rows)
open FreeSet (aux)

open FirstMask (draw)

open IntervalOrdinary (ordinary)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OnePairPhase (table)

open BinaryGate (fail)

open RefreshStep (Preserves Near value liftBit step run)

/-! ## Public state retaining the ordinary helper columns -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "t" => (width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "step₀" => 2^(width (FreeSet.index k)-3)

/-- Extract the single live column of the table. -/
def row (c : Col) (X : Tr) : Row := (fun i ↦ X.1 i c,X.2 c)

/-- Overwrite that column and retain all other public inputs. -/
def put (c : Col) (X : Tr) (Y : Row) : Tr :=
  (Matrix.of fun i j ↦ if j = c then Y.1 i else X.1 i j,
    fun j ↦ if j = c then Y.2 else X.2 j)

theorem read (c : Col) (X : Tr) (Y : Row) : row k c (put k c X Y) = Y := by
  simp [row,put]

theorem write (c : Col) (X : Tr) (Y V : Row) :
    put k c (put k c X Y) V = put k c X V := by
  ext <;> simp [put] <;> split <;> simp_all

theorem erase (c : Col) (x : Bool) (X : Tr) (Y : Row) :
    put k c (BitScale.input k {c} x X) Y = put k c X Y := by
  apply Prod.ext
  · rfl
  · funext j
    by_cases h : j = c <;> simp [put,BitScale.input,BitScale.message,h]

theorem initial (c : Col) (x : Bool) (X : Tr) :
    row k c (BitScale.input k {c} x X) = ((row k c X).1,(row k c X).2 + liftBit p x) := by
  simp [BitScale.input,BitScale.message,row,RefreshStep.half_eq]

def withRow (c : Col) (X : Tr) (F : Map) := fun (Y : Row) ↦ F (put k c X Y)

def advance (c : Col) (F : Map) (X : Tr) : Tr :=
  put k c X (step step₀ (withRow k c X F) (row k c X))

def iterate (c : Col) (F : ℕ → Map) : ℕ → Tr → Tr
  | 0,X => X
  | r+1,X => iterate c F r (advance k c (F r) X)

def recoder (c : Col) (F : ℕ → Map) (X : Tr) := row k c (iterate k c F t X)

theorem withRow_put (c : Col) (F : Map) (X : Tr) (Y : Row) :
    withRow k c (put k c X Y) F = withRow k c X F := by
  funext V
  simp only [withRow,write]

theorem withRow_input (c : Col) (F : Map) (X : Tr) (x : Bool) :
    withRow k c (BitScale.input k {c} x X) F = withRow k c X F := by
  funext V
  simp only [withRow,erase]

theorem iteration (c : Col) (F : ℕ → Map) (r : ℕ) (X : Tr) :
    row k c (iterate k c F r X) =
      run step₀ (fun u ↦ withRow k c X (F u)) r (row k c X) := by
  induction r generalizing X with
  | zero => rfl
  | succ r ih =>
    rw [iterate,ih,run]
    simp only [advance,read,withRow_put]

theorem launch (c : Col) (F : ℕ → Map) (x : Bool) (X : Tr) :
    recoder k c F (BitScale.input k {c} x X) =
      run step₀ (fun u ↦ withRow k c X (F u)) t (row k c (BitScale.input k {c} x X)) := by
  simp only [recoder,iteration,withRow_input]

end

/-! ## Average failure over ordinary helper rows -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "p" => modulus (FreeSet.index k)
local notation "J" => FreeSet.index k
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E₀" => WideCenter.radius k
local notation "step₀" => 2^(width (FreeSet.index k)-3)

theorem phases (s : Ks) (c : Col) (x : Bool) {X : Tr} (hx : X ∈ support (trial s)) :
    Near s (row k c (BitScale.input k {c} x X)) (liftBit p x) B := by
  rw [initial]
  simp [Tangent.Twin.fixed] at hx
  obtain ⟨A,f,hf,rfl⟩ := hx
  have he := narrow_support_bound J (f c)
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf c)
  simp only [Near,value,row,Pi.add_apply,vecMul,show
    (binaryEmbed s ⬝ᵥ fun i ↦ A i c : R) + f c + liftBit p x -
    (binaryEmbed s ⬝ᵥ fun i ↦ A i c : R) - liftBit p x = f c by abel]
  exact he

/-- A single circuit must work for every valid ciphertext when the
remaining ordinary public rows are fixed to a good draw. -/
def Useful (s : Ks) (c : Col) (F : Map) (X : Tr) :=
  Preserves s (withRow k c X F) step₀ (4*E₀) E₀

noncomputable def risk (c : Col) (F : Map) : ℝ :=
  𝔼 s : Ks, expectation (trial s) fun X ↦ if Useful k s c F X then (0:ℝ) else 1

theorem pointwise (h : RefreshStep.Ready k) (s : Ks) (c : Col) (F : Map) (x : Bool)
    {X : Tr} (hx : X ∈ support (trial s)) :
    fail k s (recoder k c (fun _ ↦ F) (BitScale.input k {c} x X)) (BitScale.result k x) ≤
      if Useful k s c F X then 0 else 1 := by
  rw [launch]
  by_cases hv : Useful k s c F X
  · have ht := RefreshStep.recode k h (fun _ _ ↦ hv) (phases k s c x hx)
    rw [ite_eq_left hv,fail,ite_eq_left ht]
  rw [ite_eq_right hv,fail]
  split <;> norm_num

theorem failure (h : RefreshStep.Ready k) (c : Col) (F : Map) :
    BitScale.risk k {c} (recoder k c (fun _ ↦ F)) ≤ risk k c F := by
  refine Finset.expect_le_expect fun s _ ↦ ?_
  conv_rhs => rw [← Finset.expect_const (ι := Bool) Finset.univ_nonempty
    (expectation (trial s) _)]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  refine Finset.sum_le_sum fun X _ ↦ ?_
  by_cases hx : X ∈ support (trial s)
  · exact mul_le_mul_of_nonneg_left (pointwise k h s c F x hx) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hx]

end

end FormalProof4FHE.LWE.GSWOneCircular.PublicRefresh
