import FormalProof4FHE.LWE.GSWOneCircularWordSwapLaw

/-! # A comparison on the whole batch for local pair swaps -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordSwap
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeWord (column vector bottom bottom_rep Accurate)
open NativeParity (accept)
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeBias (correlated independentMean)
open NativePublic (run bump front)
open HelperEntropy (exchange)

/-! ## Choosing pairs whose secret bits differ -/

section

variable {n m u q r b k w : ℕ}
local notation "K" => Bits n
local notation "Sel" => Fin u ↪ Fin n
local notation "Tickets" => Bits u

variable {l : ℕ}
local notation "Pool" => Fin l × Bool ↪ Fin n
local notation "Which" => Fin u ↪ Fin l
local notation "SmallKey" => Bits l

def unequal (P : Pool) (s : K) : SmallKey :=
  fun i ↦ s (P (i,false)) ^^ s (P (i,true))

noncomputable def injectBits (P : Pool) (a : SmallKey) : K :=
  Function.extend P (fun p ↦ if p.2 then a p.1 else false) (fun _ ↦ false)

theorem feed (P : Pool) (a : SmallKey) (s : K) :
    unequal P (Parity.flipBy (injectBits P a) s) = Parity.flipBy (unequal P s) a := by
  funext i
  change unequal P (Parity.combine (injectBits P a) s) i = Parity.combine (unequal P s) a i
  simp only [unequal,Parity.combine,injectBits,P.injective.extend_apply]
  cases s (P (i,false)) <;> cases s (P (i,true)) <;> cases a i <;> rfl

theorem fair (P : Pool) (F : SmallKey → ℝ) :
    (𝔼 s, F (unequal P s)) = 𝔼 x, F x := by
  let h := fun (s : K) (a : SmallKey) ↦ F (Parity.flipBy (unequal P s) a)
  have hh (s : K) : (𝔼 a, h s a) = 𝔼 x, F x :=
    Fintype.expect_equiv (Parity.flipBy (unequal P s)) _ _ (fun _ ↦ rfl)
  have he (a : SmallKey) : (𝔼 s, F (unequal P s)) = 𝔼 s, h s a := by
    symm
    exact Fintype.expect_equiv (Parity.flipBy (injectBits P a)) _ _
      (fun s ↦ congrArg F (feed P a s).symm)
  calc
    _ = 𝔼 a, 𝔼 s, h s a := (NativeWord.same_mean fun a ↦ (he a).symm).symm
    _ = _ := by rw [Finset.expect_comm]; exact NativeWord.same_mean hh

def side (P : Pool) (a : Which) (x : Tickets) : Sel where
  toFun i := P (a i,x i)
  inj' := fun _ _ h ↦ a.injective (Prod.mk.inj (P.injective h)).1

theorem side_apply (P : Pool) (a : Which) (x : Tickets) (i : Fin u) :
    side P a x i = P (a i,x i) := rfl

def opposite (x : Tickets) : Tickets := fun i ↦ !(x i)

theorem apart (P : Pool) (a : Which) (x : Tickets) :
    Apart (side P a x) (side P a (opposite x)) := by
  intro i y h
  obtain ⟨hl,hx⟩ := Prod.mk.inj (P.injective h)
  have he : i = y := a.injective hl
  subst y
  cases ht : x i <;> simp [opposite,ht] at hx

theorem choose (P : Pool) (s : K) (hs : u ≤ (NativeWord.ones (unequal P s)).card) :
    ∃ (a : Which) (x : Tickets),
      (∀ i, s (side P a x i) = true) ∧ (∀ i, s (side P a (opposite x) i) = false) := by
  obtain ⟨a,ha⟩ := NativeWord.select (unequal P s) hs
  refine ⟨a,fun i ↦ s (P (a i,true)),?_⟩
  constructor <;> intro i <;> have ht := ha i <;>
    cases hy : s (P (a i,false)) <;> cases hz : s (P (a i,true)) <;>
    simp [side_apply,opposite,unequal,hy,hz] at ht ⊢

end

/-! ## Statistical security on the entire batch with local pair swaps -/

section

variable {n m u q r b k w : ℕ}
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Fee" => (1/2:ℝ)^k
local notation "RoomFor" => NativeCube.Room u (r+1) w b k

variable {l : ℕ}
local notation "Pool" => Fin l × Bool ↪ Fin n

variable [NeZero q] (R t : ℕ) {B : ℕ}
local notation "µ" => UniformInterval.sample q R t
local notation "cost" => Reduction.loss m R t B
local notation "bill" => (m:ℝ) * (2 * (cost + Fee))
open NativeParity (offset run_range)

/-- The pairing may be different at every control column. -/
def Bound (u r b : ℕ) (P : Pool) (j : Pos) (F : Test) :=
  ∀ (a : Fin u ↪ Fin l) (x : Bits u), Local r b j (side P a x) (side P a (opposite x)) F

theorem batch {a : ℕ} (hq : q = 2^w * 2^(a+1)) (hd : r ≤ a)
    (hr : RoomFor) (hb : 2^(a+1) ≤ B)
    (s : K) (Z : Raw) (F : Test) (P : Pos → (Pool))
    (hs : ∀ j, u ≤ (NativeWord.ones (unequal (P j) s)).card)
    (hf : ∀ j, offset s Z j ≠ 0 → Bound u r b (P j) j F) :
    |run µ s Z F - run µ s 0 F| ≤ bill := by
  refine NativeWord.batch_of_accurate (u := u) R t (by positivity : 0 ≤ Fee) hb s Z F ?_
  intro j hj
  obtain ⟨a,x,he,ht⟩ := choose (P j) s (hs j)
  exact ⟨_,he,accurate hq hd hr µ s j _ _ he ht F (hf j hj a x)⟩

noncomputable def penalty (u : ℕ) (P : Pos → (Pool)) (s : K) :=
  ∑ j, NativeWord.penalty u (unequal (P j) s)

theorem penalty_nonneg (u : ℕ) (P : Pos → (Pool)) (s : K) : 0 ≤ penalty u P s := by
  unfold penalty NativeWord.penalty
  positivity

theorem ready (P : Pos → (Pool)) (s : K) (h : penalty u P s < 1) (j : Pos) :
    u ≤ (NativeWord.ones (unequal (P j) s)).card := by
  by_contra! he
  apply h.not_ge
  refine (NativeWord.penalty_large _ he.le).trans ?_
  exact Finset.single_le_sum (f := fun i ↦ NativeWord.penalty u (unequal (P i) s))
    (fun _ _ ↦ by unfold NativeWord.penalty; positivity) (Finset.mem_univ j)

theorem penalty_le (P : Pos → (Pool)) (hl : 3*(u+k) ≤ l) :
    (𝔼 s, penalty u P s) ≤ m*Fee := by
  simp only [penalty,Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (g := fun _ ↦ Fee) ?_).trans_eq (by simp)
  intro j _
  rw [fair (P j) (NativeWord.penalty u)]
  exact NativeWord.penalty_le hl

theorem averaged {a : ℕ} (hq : q = 2^w * 2^(a+1)) (hd : r ≤ a)
    (hr : RoomFor) (hb : 2^(a+1) ≤ B)
    (P : Pos → (Pool)) (hl : 3*(u+k) ≤ l) (Z : K → Raw) (F : K → Test)
    (hf : ∀ s j, offset s (Z s) j ≠ 0 → Bound u r b (P j) j (F s)) :
    (𝔼 s, |run µ s (Z s) (F s) - run µ s 0 (F s)|) ≤ bill + (m:ℝ)*Fee := by
  have he (s : K) : |run µ s (Z s) (F s) - run µ s 0 (F s)| ≤ bill + penalty u P s := by
    by_cases hp : penalty u P s < 1
    · exact le_add_of_le_of_nonneg (batch R t hq hd hr hb s (Z s) (F s) P
        (ready P s hp) (hf s)) (penalty_nonneg _ _ _)
    have hh := run_range µ s (Z s) (F s)
    have hg := run_range µ s 0 (F s)
    have ht : 0 ≤ bill := by unfold Reduction.loss; positivity
    exact abs_sub_le_iff.mpr ⟨by linarith [hh.2,hg.1],by linarith [hg.2,hh.1]⟩
  refine (Finset.expect_le_expect fun s _ ↦ he s).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (penalty_le P hl)

end

end FormalProof4FHE.LWE.GSWOneCircular.WordSwap
