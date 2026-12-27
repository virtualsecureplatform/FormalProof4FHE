import FormalProof4FHE.LWE.GSWOneCircularRowColumnEstimate

/-! # Charging only high off-diagonal columns in a chosen order -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Pivotal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

/-! ## A chosen order on the high off-diagonal columns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Y" => Affine.Body k
local notation "RingK" => ZMod (modulus k)
local notation "T" => (@Finset.univ (Fin (dimension k)) _)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "M" => count k
local notation "Ar" => Bits (dimension k) → Affine.Body k

local notation "high" => NativeHints.upperPart k Finset.univ
local notation "Order" => Equiv.Perm (Fin (count k))

def initial (σ : Order) (a : ℕ) (s : Ks) : Y :=
  fun c ↦ if (σ.symm c).val < a then high s c else 0

def earlier (σ : Order) (c : Col) : Ar := initial k σ (σ.symm c).val

theorem disjoint (σ : Order) (c : Col) (s : Ks) : earlier k σ c s c = 0 := by
  simp [earlier,initial]

theorem first (σ : Order) : initial k σ 0 = 0 := by
  funext s c
  simp [initial]

theorem last (σ : Order) : initial k σ M = high := by
  funext s c
  simp [initial]

theorem step (σ : Order) (a : Col) :
    initial k σ (a.val+1) = fun s ↦
      earlier k σ (σ a) s + Pi.single (σ a) (high s (σ a)) := by
  funext s c
  by_cases he : c = σ a
  · subst c
    simp [initial,disjoint]
  have hn : (σ.symm c).val ≠ a.val :=
    fun h ↦ he (σ.symm_apply_eq.mp (Fin.ext h))
  rw [Pi.add_apply,Pi.single_eq_of_ne he,add_zero,earlier,σ.symm_apply_apply]
  unfold initial
  simp only [show (σ.symm c).val < a.val+1 ↔ (σ.symm c).val < a.val by omega]

def Active (c : Col) (i j : I) (b : Fin Wg) :=
  c = levelRow k (i,j.succ) b ∧ i ≠ j ∧ cutoff k ≤ b.val

theorem support (c : Col) :
    (∀ s, high s c = 0) ∨ ∃ i j b, Active k c i j b := by
  refine NativeCarry.each k (P := fun a ↦
    (∀ s, high s a = 0) ∨ ∃ i j b, Active k a i j b) ?_ ?_ c
  · exact fun i ↦ Or.inl fun s ↦ NativeHints.upper_public k T s i
  rintro ⟨i,j⟩ b
  cases j using Fin.cases with
  | zero =>
    exact Or.inl fun s ↦ NativeHints.upper_elsewhere k T s (i,0) b (by simp [NativeHints.internal])
  | succ j =>
    by_cases he : i = j
    · exact Or.inl fun s ↦ NativeHints.upper_elsewhere k T s (i,j.succ) b
        (by simp [NativeHints.internal,he])
    by_cases hb : cutoff k ≤ b.val
    · exact Or.inr ⟨i,j,b,rfl,he,hb⟩
    exact Or.inl fun s ↦ (NativeHints.upper_pair k T s i j b
      (Finset.mem_univ _) (Finset.mem_univ _) he).trans (ite_eq_right (fun h ↦ hb h.1))

theorem present {c : Col} {i j : I} {b : Fin Wg} (h : Active k c i j b)
    {p : I} (hp : p = i ∨ p = j) (s : Ks) (hu : high s c ≠ 0) :
    s p = true ∧ high s c = (2:RingK)^b.val*(-1) := by
  obtain ⟨rfl,he,hb⟩ := h
  rw [NativeHints.upper_pair k T s i j b (Finset.mem_univ _) (Finset.mem_univ _) he] at hu ⊢
  split at hu
  · rename_i ht
    refine ⟨?_,by rw [ite_eq_left ht,mul_neg_one]⟩
    rcases hp with rfl|rfl
    · exact ht.2.1
    exact ht.2.2
  exact (hu rfl).elim

end

/-! ## Comparing the columns one at a time with all responses fixed -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "T" => (@Finset.univ (Fin (dimension k)) _)

local notation "Col" => Fin (count k)
local notation "M" => count k
local notation "W" => width k
local notation "Ar" => Bits (dimension k) → Affine.Body k

local notation "high" => NativeHints.upperPart k Finset.univ
local notation "Order" => Equiv.Perm (Fin (count k))
local notation "base" => NativeHints.adjust k Finset.univ

def Allows (D : offer) (σ : Order) (r : ℕ) :=
  ∀ c i j b, Active k c i j b → ∃ p, (p = i ∨ p = j) ∧
    ∀ l, b.val ≤ l → l < W → RowColumn.Flat k D c l (row k p (earlier k σ c)) r

noncomputable def mass (σ : Order) (D : offer) (Z : Obs) (a : ℕ) :=
  𝔼 s, price k D Z (initial k σ a) s

theorem increment {d r : ℕ} (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) (h : Allows k D σ r)
    (hn : 2*k ≤ N) (hr : (N+1)^d*r ≤ 2^(N-2*k)) (a : Col) :
    |mass k σ D Z (a.val+1) - mass k σ D Z a.val| ≤ bill k ε + bill k ε := by
  rw [mass,mass,step,← Finset.expect_sub_distrib]
  rcases support k (σ a) with he|⟨i,j,b,ha⟩
  · have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (fun _ ↦ false) 0)
    simp only [earlier,σ.symm_apply_apply,he,Pi.single_zero,add_zero,sub_self,
      Finset.expect_const Finset.univ_nonempty,abs_zero]
    unfold bill
    positivity
  obtain ⟨p,hp,hu⟩ := h _ _ _ _ ha
  refine (Finset.abs_expect_le _ _).trans ?_
  have hb := RowColumn.pivot k d D p (σ a) (earlier k σ (σ a)) Z hc
    (b.isLt.le : b.val ≤ W) hu hn hr (-1) (fun s ↦ high s (σ a)) (present k ha hp)
  simpa only [earlier,σ.symm_apply_apply] using hb

theorem accumulate {d r : ℕ} (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) (h : Allows k D σ r)
    (hn : 2*k ≤ N) (hr : (N+1)^d*r ≤ 2^(N-2*k)) (a : ℕ) (ha : a ≤ M) :
    |mass k σ D Z a - mass k σ D Z 0| ≤ a * (bill k ε + bill k ε) := by
  induction a with
  | zero => simp
  | succ a ih =>
    refine (abs_sub_le _ (mass k σ D Z a) _).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((a:ℝ)*_)]
    have ht := increment k D Z σ hc h hn hr ⟨a,ha⟩
    exact add_le_add ht (ih (Nat.le_of_succ_le ha))

def origin := base (record k T (fun _ ↦ false))

theorem fixed (D : offer) (s : Ks) (u : Ar) :
    observeBody k D s (body k T s + u s) = price k D (origin k) u s := by
  have he : record k T s = record k T (fun _ ↦ false) := by
    funext i
    have := i.property
    simp at this
  rw [RelativeMask.offset,he]
  rfl

noncomputable def loss (ε : ℝ) := M * (bill k ε + bill k ε)

theorem finite {d r : ℕ} (D : offer) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) (h : Allows k D σ r)
    (hn : 2*k ≤ N) (hr : (N+1)^d*r ≤ 2^(N-2*k)) :
    internalGap k T D ≤ loss k ε := by
  have he := accumulate k D (origin k) σ hc h hn hr M le_rfl
  have h0 (s : Ks) : observeBody k D s (body k T s) = price k D (origin k) 0 s := by
    simpa only [Pi.zero_apply,add_zero] using fixed k D s 0
  rw [mass,mass,first,last] at he
  simp only [internalGap,Finset.expect_sub_distrib,h0,fixed k D _ (high)]
  exact he

end

end FormalProof4FHE.LWE.GSWOneCircular.Pivotal
