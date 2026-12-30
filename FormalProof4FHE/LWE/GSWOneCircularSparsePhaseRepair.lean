import FormalProof4FHE.LWE.GSWOneCircularOnePairPhaseSecurity

/-! # Sparse corrections of the simulated phases -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SparsePhase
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

open PhaseBatch (Fits success)

open OnePairPhase (table bad miss Good)

/-! ## Recording a sparse set of positions and their product bits -/

section
variable {r : ℕ} {α : Type}

noncomputable def decode (y : Fin r → Option (α × Bool)) (c : α) : Option Bool :=
  if h : ∃ i b, y i = some (c,b) then some h.choose_spec.choose else none

theorem code (T : Finset α) (z : α → Bool) (ht : T.card ≤ r) :
    ∃ y : Fin r → Option (α × Bool), ∀ c, decode y c = if c ∈ T then some (z c) else none := by
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := Fin r)
    (by rw [Fintype.card_coe,Fintype.card_fin]; exact ht)
  let y := fun i ↦ if h : ∃ x, E x = i then some (h.choose.val,z h.choose.val) else none
  have mem (i : Fin r) (c : α) (b : Bool) (h : y i = some (c,b)) : c ∈ T ∧ b = z c := by
    unfold y at h
    split at h
    next hi =>
      have he := Option.some.inj h
      have hc := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change hi.choose.val = c at hc
      subst c
      exact ⟨hi.choose.property,hb.symm⟩
    contradiction
  refine ⟨y,fun c ↦ ?_⟩
  unfold decode
  split
  next h =>
    obtain ⟨ht',he⟩ := mem _ _ _ h.choose_spec.choose_spec
    rw [ite_eq_left ht',he]
  next h =>
    rw [ite_eq_right]
    intro hc
    have hh : ∃ x, E x = E ⟨c,hc⟩ := ⟨_,rfl⟩
    apply h
    refine ⟨E ⟨c,hc⟩,z c,?_⟩
    simp only [y,dite_eq_left hh,E.injective hh.choose_spec]

end

/-! ## Replacing a bounded number of inaccurate columns -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "p" => modulus (FreeSet.index k)
local notation "Z" => IntervalOrdinary.correction k
local notation "D" => WideCenter.room k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "ListOf" r:arg => Fin r → Option (Fin (Nat.choose (aux k) 2) × Bool)

variable {r : ℕ}

def signal (x : Bool) : R := if x then -(2^b) else 0

def bit (s : Ks) (c : Col) := s (Half.pair c).1 && s (Half.pair c).2

theorem bit_eq (s : Ks) (c : Col) : signal k (bit k s c) = Z s c := by
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  rw [bit,Half.pair_rank,IntervalOrdinary.entry]
  cases hi : s i <;> cases hj : s j <;> simp [signal,binaryEmbed,hi,hj]

noncomputable def replace (y : ListOf r) (X : Tr) : Tr :=
  (Matrix.of fun u c ↦ if decode y c = none then X.1 u c else 0,
    fun c ↦ match decode y c with
      | none => X.2 c
      | some x => signal k x)

theorem phase (y : ListOf r) (s : Ks) (X : Tr) (c : Col) :
    PhaseBatch.phase k s (replace k y X) c =
      match decode y c with
      | none => PhaseBatch.phase k s X c
      | some x => signal k x := by
  cases he : decode y c <;> simp [PhaseBatch.phase,replace,he,vecMul,dotProduct]

def Correct (s : Ks) (X : Tr) (c : Col) :=
  B + (LatticeCrypto.centeredRepr ((PhaseBatch.phase k s X - Z s) c)).natAbs ≤ D

noncomputable def failures (s : Ks) (X : Tr) :=
  Finset.univ.filter (fun c ↦ ¬ Correct k s X c)

theorem recover (he : B ≤ D) (s : Ks) (X : Tr) (hm : (failures k s X).card ≤ r) :
    ∃ y : ListOf r, Fits k s (replace k y X) := by
  obtain ⟨y,hy⟩ := code _ (bit k s) hm
  refine ⟨y,fun c ↦ ?_⟩
  rw [Pi.sub_apply,phase,hy]
  by_cases hc : c ∈ failures k s X
  · simp only [ite_eq_left hc,bit_eq,sub_self]
    have hz := centeredRepr_natCast_natAbs_le («q» := p) 0
    simp only [Nat.cast_zero] at hz
    exact (Nat.add_le_add_left hz _).trans he
  · rw [ite_eq_right hc]
    simp only [failures,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hc
    exact hc

end

/-! ## Charging the number of incorrect positions in expectation -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "n" => Nat.choose (aux k) 2
local notation "D" => WideCenter.room k
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "ListOf" r:arg => Fin r → Option (Fin (Nat.choose (aux k) 2) × Bool)

theorem point (r : ℕ) (he : B ≤ D) (s : Ks) (X : Tr) :
    (r:ℝ)+1 ≤ ((failures k s X).card:ℝ) +
      ((r:ℝ)+1) * ∑ y : ListOf r, PhaseBatch.mark k s (replace k y X) := by
  have hn (y : ListOf r) (_ : y ∈ Finset.univ) :
      0 ≤ PhaseBatch.mark k s (replace k y X) := by
    unfold PhaseBatch.mark
    split <;> norm_num
  by_cases hm : (failures k s X).card ≤ r
  · obtain ⟨y,hy⟩ := recover k he s X hm
    refine le_add_of_nonneg_of_le (Nat.cast_nonneg _) (le_mul_of_one_le_right (by positivity) ?_)
    exact le_trans (by simp [PhaseBatch.mark,hy]) (Finset.single_le_sum hn (Finset.mem_univ y))
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (Finset.sum_nonneg hn))
  exact_mod_cast Nat.lt_of_not_ge hm

variable {i j : Fin (aux k)} (h : i < j) (U : IntervalTriangle.Table k →
  (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k)))

theorem count_bad (s : Ks) (X : Tr) :
    ((failures k s (table k h U X)).card:ℝ) = ∑ c, bad k h U s X c := by
  unfold failures
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  unfold bad miss
  have hh := OnePairPhase.fits k h U s X c
  change Good k i j _ (U _) ↔ Correct k s (table k h U X) c at hh
  split <;> split <;> tauto

theorem total (r : ℕ) (he : B ≤ D) :
    (r:ℝ)+1 ≤ (n:ℝ) * OnePairPhase.error k i j U +
      ((r:ℝ)+1) * ∑ y : ListOf r, success k (replace k y ∘ table k h U) := by
  have hh (s : Ks) := UniversalShuffle.integrate (trial s)
    (fun X ↦ point k r he s (table k h U X))
  have ht := Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ hh s)
  simp only [count_bad,expectation_const,expectation_add,expectation_const_mul,
    OnePairPhase.exchange,Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_sum_comm,OnePairPhase.mean,Finset.expect_const Finset.univ_nonempty,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact ht

end

end FormalProof4FHE.LWE.GSWOneCircular.SparsePhase
