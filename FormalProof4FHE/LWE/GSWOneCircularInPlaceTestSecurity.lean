import FormalProof4FHE.LWE.GSWOneCircularSharedColumnComparison

/-! # Weak testing security for a public addition in the first triangular response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.InPlaceTest
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalOrdinary (Readers Efficient)
open SharedColumn (reader post Compatible)
open TriangleWeak (Weak)

/-! ## A single short response shifted below the product coefficient -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "J" => FreeSet.index k
local notation "w" => width (FreeSet.index k)
local notation "d" => aux k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "H" => (2 : ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
  width (FreeSet.index k)/3)
local notation "S" => WideCenter.radius k
local notation "t" => WideCenter.depth k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "m" => width (FreeSet.index k)/3
local notation "V" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k)/3)
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "src" => IntervalTriangle.source k

def Reaches (y : Tag) := ∃ c, V * y c = H

def pulse : Tag := fun c ↦ if c.val = 0 then (2:R)^(b-m) else 0

theorem reaches (hr : 1 ≤ FreeSet.rounds k) : Reaches k (pulse k) := by
  have hd : 2 ≤ d := by
    unfold FreeSet.aux
    exact le_trans (by omega : 2 ≤ 2 * FreeSet.rounds k)
      (Nat.le_mul_of_pos_right _ (by unfold width scale; positivity))
  refine ⟨⟨0,Nat.choose_pos hd⟩,?_⟩
  simp only [pulse,↓reduceIte,← pow_add,Nat.add_sub_of_le (show m ≤ b by omega)]

theorem annihilate : V * H = 0 := by
  rw [← pow_add,Nat.add_sub_of_le (show m ≤ w by omega),← Nat.cast_ofNat,← Nat.cast_pow,
    show 2^w = modulus J by unfold modulus; rfl,ZMod.natCast_self]

theorem compatible (he : B + 2 ≤ S) : Compatible V := by
  apply SharedColumn.power
  by_contra! hh
  have hm : m = 0 := by omega
  simp [WideCenter.radius,hm] at he

noncomputable def gap (y : Tag) (F : Test) :=
  |score src F - score src (post y F)|

noncomputable def votes (y : Tag) (r : ℕ) (F : offer) : Test :=
  if h : Reaches k y then reader h.choose V S t (TriangleWeak.reader k r F)
  else TriangleWeak.reader k r F

noncomputable def budget (r : ℕ) (P : Polynomial ℕ) := FirstMask.budget (TriangleWeak.budget r P)

theorem efficient (y : Tag) (r : ℕ) (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (wires k) F (P.eval k)) :
    Mixture T (votes k y r F) ((budget r P).eval k) ∧
    Mixture T (post y (votes k y r F)) ((budget r P).eval k) := by
  have hu := TriangleWeak.efficient k r P F hf
  have hh := FirstMask.bound k (TriangleWeak.budget r P)
  unfold FirstMask.gates at hh
  unfold votes budget
  split
  · rename_i h
    have hd := SharedColumn.read_size h.choose V S t hu
    exact ⟨TableMoment.grow hd (by omega),
      TableMoment.grow (SharedColumn.post_size y hd) (by omega)⟩
  exact ⟨TableMoment.grow hu (by omega),
    TableMoment.grow (SharedColumn.post_size y hu) (by omega)⟩

end

/-! ## Comparing the two voting experiments on one input -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "J" => FreeSet.index k
local notation "S" => WideCenter.radius k
local notation "t" => WideCenter.depth k
local notation "χ" => narrow (FreeSet.index k)
local notation "V" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k)/3)
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "src" => IntervalTriangle.source k
local notation "coin" => ($ᵗ IntervalTriangle.Table k)

noncomputable def allowance (r : ℕ) :=
  2^(TriangleWeak.levels k r) * SplitCenter.cost k +
    2^(TriangleWeak.levels k r) * IntervalTriangle.cost k

theorem genuine (he : B+2 ≤ S) (hv : B ≤ v) (c : Col) (r : ℕ) (F : offer) :
    |score src (reader c V S t (TriangleWeak.reader k r F)) -
      score src (TriangleWeak.reader k r F)| ≤ allowance k r := by
  have h := VoteCurve.transport (IntervalTriangle.source k) (TriangleShuffle.reader k F)
    (VoteCurve.toss (honest >>= F) (fair >>= F)) (honest >>= F) (TriangleWeak.levels k r)
    (TriangleShuffle.source k hv F)
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (le_trans (abs_sub_comm _ _).le h))
  refine SharedColumn.actual c (compatible k he) (annihilate k) S t χ B
    (narrow_support_bound J) (TriangleWeak.reader k r F) _ _ fun s e z hh hz ↦ ?_
  exact SplitCenter.ballot k F s _ (SplitCenter.fits k e z hh fun j ↦
    (Nat.add_le_add_left (hz j) _).trans (by rw [← add_assoc]; exact WideCenter.enough k he)) r

theorem shifted (he : B+2 ≤ S) {y : Tag} (hy : Reaches k y) (r : ℕ) (F : offer) :
    |score src (post y (votes k y r F)) - score coin (TriangleWeak.reader k r F)| ≤
      SampleTest.charge k + IntervalOrdinary.bias k (post y (votes k y r F)) := by
  rw [votes,dite_eq_left hy]
  exact SharedColumn.ordinary hy.choose (compatible k he) (annihilate k) S t χ B
    (narrow_support_bound J) y hy.choose_spec (TriangleWeak.reader k r F)

theorem compare (he : B+2 ≤ S) (hv : B ≤ v) {y : Tag} (hy : Reaches k y)
    (r : ℕ) (F : offer) :
    |gap k y (votes k y r F) - TriangleWeak.outcome k r F| ≤
      allowance k r + (SampleTest.charge k + IntervalOrdinary.bias k (post y (votes k y r F))) := by
  unfold gap TriangleWeak.outcome IntervalTriangle.difference
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ (shifted k he hy r F))
  rw [votes,dite_eq_left hy]
  exact genuine k he hv hy.choose r F

end

theorem allowance_small (r : ℕ) : negligible (fun i ↦ ENNReal.ofReal (allowance i r)) := by
  refine negligible_ofReal_add (SplitCenter.ballot_small r) ?_
  have h (i : ℕ) : 2^(TriangleWeak.levels i r) ≤ (TriangleWeak.cap r).eval i :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _).trans (TriangleWeak.upper i r)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using!
    TriangleWeak.multiply (TriangleWeak.cap r) h IntervalTriangle.small_cost

/-! ## An equivalent weak test on one public shift inside the original table -/

section

abbrev Shifts := ∀ i, Fin ((aux i).choose 2) → ZMod (modulus (FreeSet.index i))

def Compiled (y : Shifts) (F : Observers) :=
  ∀ r : ℕ, Weak (fun i ↦ gap i (y i) (votes i (y i) r (F i)))

def Private := ∀ (P : Polynomial ℕ) (F : Readers), Efficient P F →
  Weak (fun i ↦ gap i (pulse i) (F i))
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem compiled (hl : regular) {y : Shifts} (hy : ∀ᶠ i in atTop, Reaches i (y i))
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Compiled y F := by
  rw [TriangleWeak.compiled hl P F hf]
  apply forall_congr'
  intro r
  let G : Readers := fun i ↦ post (y i) (votes i (y i) r (F i))
  have hg : Efficient (budget r P) G := fun i ↦ (efficient i (y i) r P _ (hf i)).2
  symm
  refine SampleTest.weak_iff (negligible_ofReal_add (allowance_small r)
    (negligible_ofReal_add SampleTest.small (IntervalOrdinary.secure hl _ G hg))) ?_
  filter_upwards [WideCenter.plenty,IntervalTriangle.enough,hy] with i hi hh hu
  exact compare i hi hh hu r _

theorem reaches_pulse : ∀ᶠ i in atTop, Reaches i (pulse i) :=
  (FreeSet.growing.eventually (eventually_ge_atTop 1)).mono fun i hi ↦ reaches i hi

theorem full_iff (hl : regular) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled pulse F :=
  ⟨fun h P F hf ↦ (compiled hl reaches_pulse P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl reaches_pulse P F hf).mpr (h P F hf)⟩

theorem family (hl : regular) (ha : Private) : Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,(full_iff hl).mpr fun P F hf r ↦ ?_⟩
  exact ha (budget r P) (fun i ↦ votes i (pulse i) r (F i))
    (fun i ↦ (efficient i (pulse i) r P _ (hf i)).1)

end

end FormalProof4FHE.LWE.GSWOneCircular.InPlaceTest
