import FormalProof4FHE.LWE.GSWOneCircularResponseFlipBit

/-! # Weak testing security for a single flipped response bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseFlip
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleWeak (Weak)

open SumVotes (Dominated Covered Laws Compiled Private)

/-! ## Polynomial cost for changing one bit of an adaptively chosen response -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "w" => width (FreeSet.index k)
local notation "n" => Nat.choose (aux k) 2
local notation "S" => WideCenter.radius k
local notation "Tr" => IntervalTriangle.Table k
local notation "m" => width (FreeSet.index k)/3
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "src" => IntervalTriangle.source k
local notation "bitAt" => width (FreeSet.index k) - width (FreeSet.index k)/3 - width (FreeSet.index k)/3

theorem exists_column (hr : 1 ≤ FreeSet.rounds k) : 0 < n := by
  obtain ⟨c,_⟩ := InPlaceTest.reaches k hr
  exact Nat.zero_lt_of_lt c.isLt

theorem within (hp : B+2 ≤ S) : bitAt < w := by
  by_contra! h
  have hm : m = 0 := by omega
  simp [WideCenter.radius,hm] at hp

theorem count_bound (hk : 8192 ≤ k) : Fintype.card (Col × Bool) ≤ k^11 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have hn := SumVotes.columns k
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq] at hn
  calc
    _ ≤ (2*(k+1)^5)^2*2 := Nat.mul_le_mul_right _ hn
    _ = 8*(k+1)^10 := by ring
    _ ≤ 8*(2*k)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 8192*k^10 := by ring
    _ ≤ k*k^10 := Nat.mul_le_mul_right _ hk
    _ = _ := by ring

theorem adaptive (hh : bitAt < w) (hn : 0 < n) (hk : 8192 ≤ k)
    (pick : Tr → ProbComp (Col)) :
    Dominated k (law k pick (flip k)) ((k:ℝ)^11) := by
  let _ : Nonempty (Col) := ⟨⟨0,hn⟩⟩
  refine menu k pick (flip k) (shifts k) (valid k)
    (fun X c ↦ ⟨_,represent k hh X c⟩) ?_
  exact_mod_cast count_bound k hk

def first (X : Tr) : Tr :=
  if h : 0 < n then flip k X ⟨0,h⟩ else X

def changed : ProbComp Tr := first k <$> src

theorem fixed (hh : bitAt < w) (hn : 0 < n) (hk : 8192 ≤ k) :
    Dominated k (changed k) ((k:ℝ)^11) := by
  have ht := adaptive k hh hn hk (fun _ ↦ pure ⟨0,hn⟩)
  simpa only [law,LawfulMonad.pure_bind,changed,map_eq_bind_pure_comp,Function.comp_def,first,
    dite_eq_left hn] using ht

end

/-! ## Weak testing for the first response bit or any adaptively chosen position -/

section

def Adaptive (μ : Laws) :=
  ∀ᶠ i in atTop, ∃ pick : Table i → ProbComp (Fin ((aux i).choose 2)),
    μ i = law i pick (flip i)

theorem covered {μ : Laws} (h : Adaptive μ) : Covered μ := by
  refine ⟨11,?_⟩
  filter_upwards [h,WideCenter.plenty,FreeSet.growing.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 8192] with i hi hp hr hk
  obtain ⟨pick,he⟩ := hi
  rw [he]
  exact adaptive i (within i hp) (exists_column i hr) hk pick

theorem first_covered : Covered changed := by
  refine ⟨11,?_⟩
  filter_upwards [WideCenter.plenty,FreeSet.growing.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 8192] with i hp hr hk
  exact fixed i (within i hp) (exists_column i hr) hk
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem adaptive_iff (hl : regular) {μ : Laws} (h : Adaptive μ) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled μ F :=
  SumVotes.full_iff hl (covered h)

theorem full_iff (hl : regular) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled changed F :=
  SumVotes.full_iff hl first_covered

theorem family (hl : regular) (ha : Private changed) :
    Operational.Reusable noise ∧ Full :=
  SumVotes.family hl first_covered ha

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseFlip
