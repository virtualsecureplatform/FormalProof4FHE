import FormalProof4FHE.LWE.GSWOneCircularRefreshTraceCalls

/-! # The current call has an unused ordinary mask and offset -/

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

open Recycle (rows)
open FreeSet (aux)

open IntervalOrdinary (ordinary)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open BinaryGate (fail)

open RefreshStep (prepare run)

open PublicRefresh (row put withRow recoder)

open SmudgedRow (offset bump exactRow moved penalty errorRate)

/-! ## Selecting the reserved rows for the public circuit -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "t" => (width (FreeSet.index k)/3)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "step₀" => 2^(width (FreeSet.index k)-3)
local notation "Ω" => ZMod (2^(width (FreeSet.index k)-3))
local notation "Tape" => Fin (width (FreeSet.index k)/3) → ZMod (2^(width (FreeSet.index k)-3))

/-- Each round has one reserved ordinary zero row. The refresh circuit
itself uses the live column and the unreserved helper columns. -/
structure Slots (c : Col) (j : ℕ → Col) (F : Map) : Prop where
  apart : ∀ i, j i ≠ c
  distinct : ∀ i < t, ∀ l < t, i ≠ l → j i ≠ j l
  ignore : ∀ i < t, ∀ (X : Tr) (Y : Row), F (put k (j i) X Y) = F X

def coins (T : Tape) (i : ℕ) : Ω := if h : i < t then T ⟨i,h⟩ else 0

def zeros (j : ℕ → Col) (X : Tr) (i : ℕ) := row k (j i) X
def start (c : Col) (x : Bool) (X : Tr) := row k c (BitScale.input k {c} x X)

def instruction (c l : Col) (F : Map) (z : Ω) (X : Tr) :=
  F (put k c X (moved k (row k l X) z (row k c X)))

def program (c : Col) (j : ℕ → Col) (F : Map) (T : Tape) (i : ℕ) :=
  instruction k c (j i) F (coins k T i)

def output (c : Col) (j : ℕ → Col) (F : Map) (T : Tape) :=
  recoder k c (program k c j F T)

theorem other {c l : Col} (h : l ≠ c) (X : Tr) (Y : Row) :
    row k l (put k c X Y) = row k l X := by
  simp [PublicRefresh.row,put,h]

theorem commute {c l : Col} (h : l ≠ c) (X : Tr) (Y V : Row) :
    put k c (put k l X V) Y = put k l (put k c X Y) V := by
  apply Prod.ext
  · ext i j
    by_cases hj : j = c <;> simp [put,hj,h.symm]
  funext j
  by_cases hj : j = c <;> simp [put,hj,h.symm]

theorem unchanged {c : Col} {j : ℕ → Col} {F : Map} (hj : Slots k c j F) {i : ℕ}
    (hi : i < t) (X : Tr) (V : Row) :
    withRow k c (put k (j i) X V) F = withRow k c X F := by
  funext Y
  simp only [withRow,commute k (hj.apart i),hj.ignore i hi]

theorem instructions {c : Col} {j : ℕ → Col} {F : Map} (hj : Slots k c j F)
    (X : Tr) (T : Tape) :
    (fun i ↦ withRow k c X (program k c j F T i)) =
      calls k (withRow k c X F) (zeros k j X) (coins k T) := by
  funext i Y
  simp only [withRow,program,instruction,other k (hj.apart i),PublicRefresh.read,
    PublicRefresh.write,calls,Function.comp_apply,zeros]

theorem result {c : Col} {j : ℕ → Col} {F : Map} (hj : Slots k c j F)
    (X : Tr) (T : Tape) (x : Bool) :
    output k c j F T (BitScale.input k {c} x X) =
      run step₀ (calls k (withRow k c X F) (zeros k j X) (coins k T)) t (start k c x X) := by
  rw [output,PublicRefresh.launch,instructions k hj]
  rfl

end

/-! ## A call is independent of the reserved mask and offset until they are used -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "t" => (width (FreeSet.index k)/3)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "step₀" => 2^(width (FreeSet.index k)-3)
local notation "Ω" => ZMod (2^(width (FreeSet.index k)-3))
local notation "Tape" => Fin (width (FreeSet.index k)/3) → ZMod (2^(width (FreeSet.index k)-3))

def prepared (c : Col) (j : ℕ → Col) (F : Map) (x : Bool) (X : Tr) (T : Tape) (i : Fin t) :=
  prepare step₀ (prior k (calls k (withRow k c X F) (zeros k j X) (coins k T))
    i.val t (start k c x X))

def reroll (i : Fin t) (u : Ω) (T : Tape) := T + Pi.single i u

theorem entry (T : Tape) (i : Fin t) :
    coins k T i.val = T i := by
  simp [coins,i.isLt]

theorem unseen {c : Col} {j : ℕ → Col} {F : Map} (hj : Slots k c j F)
    (x : Bool) (X : Tr) (T : Tape) (i : Fin t) (V : Row) (u : Ω) :
    prepared k c j F x (put k (j i.val) X V) (reroll k i u T) i =
      prepared k c j F x X T i := by
  have hx : start k c x (put k (j i.val) X V) = start k c x X := by
    simp only [start,PublicRefresh.initial,other k (hj.apart i.val).symm]
  rw [prepared,prepared,unchanged k hj i.isLt,hx]
  apply congrArg (RefreshStep.prepare step₀)
  apply before
  · intro l hl h
    exact other k (hj.distinct l h i.val i.isLt (by omega)) X V
  intro l hl h
  have hn : (⟨l,h⟩ : Fin t) ≠ i := by intro he; have := congrArg Fin.val he; simp at this; omega
  simp [coins,h,reroll,Pi.single_eq_of_ne hn]

noncomputable def charge (s : Ks) (c : Col) (j : ℕ → Col) (F : Map) (x : Bool)
    (X : Tr) (T : Tape) (i : Fin t) :=
  penalty k s (withRow k c X F)
    (query k (withRow k c X F) (zeros k j X) (coins k T) (start k c x X) t i.val)

theorem exposed {c : Col} {j : ℕ → Col} {F : Map} (hj : Slots k c j F)
    (s : Ks) (x : Bool) (X : Tr) (T : Tape) (i : Fin t) (V : Row) (u : Ω) :
    charge k s c j F x (put k (j i.val) X V) (reroll k i u T) i =
      penalty k s (withRow k c X F) (prepared k c j F x X T i + V + bump k (T i + u)) := by
  change penalty k s _ (moved k (row k (j i.val) _) (coins k _ i.val)
    (prepared k c j F x (put k (j i.val) X V) (reroll k i u T) i)) = _
  rw [unseen k hj,unchanged k hj i.isLt,PublicRefresh.read,entry]
  simp [moved,reroll]

end

/-! ## Averaging over the unseen entries -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "t" => (width (FreeSet.index k)/3)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "Ω" => ZMod (2^(width (FreeSet.index k)-3))
local notation "Tape" => Fin (width (FreeSet.index k)/3) → ZMod (2^(width (FreeSet.index k)-3))

def vary (s : Ks) (l : Col) (a : A₀) (X : Tr) :=
  put k l X (row k l X + exactRow k s a)

theorem randomized (hr : SmudgedRow.Ready k)
    {c : Col} {j : ℕ → Col} {F : Map} (hj : Slots k c j F)
    (s : Ks) (x : Bool) (X : Tr) (T : Tape) (i : Fin t) :
    (𝔼 a : A₀, 𝔼 u : Ω, charge k s c j F x
      (vary k s (j i.val) a X) (reroll k i u T) i) ≤ 8 * errorRate k s (withRow k c X F) := by
  let Y := prepared k c j F x X T i + row k (j i.val) X
  have hp := SmudgedRow.price k hr s (withRow k c X F) Y
  refine le_trans ?_ (hp.trans (mul_le_mul_of_nonneg_left
    (SmudgedRow.average k hr s _) (by norm_num)))
  refine le_of_eq (Finset.expect_congr rfl fun a _ ↦ ?_)
  refine Fintype.expect_equiv (Equiv.addLeft (T i)) _ _ fun u ↦ ?_
  rw [vary,exposed k hj,← add_assoc]
  rfl

theorem bound (hr : SmudgedRow.Ready k) {c : Col} {j : ℕ → Col} {F : Map}
    (hj : Slots k c j F) (s : Ks) (x : Bool) (T : Tape)
    {X : Tr} (hx : X ∈ support (trial s)) :
    fail k s (output k c j F T (BitScale.input k {c} x X)) (BitScale.result k x) ≤
      ∑ i : Fin t, charge k s c j F x X T i := by
  rw [result k hj]
  exact loss k hr _ _ _ (PublicRefresh.phases k s c x hx)
    (fun i _ ↦ SmudgedRow.zero k s (j i) hx)

end

end FormalProof4FHE.LWE.GSWOneCircular.RefreshTrace
