import FormalProof4FHE.LWE.GSWOneCircularPivotalSecurity
import FormalProof4FHE.LWE.GSWOneCircularReorderLogWindow

/-! # Choosing the pivotal row separately for every column -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowChoices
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
open Pivotal (mass Active initial earlier origin budget)

/-! ## Using any set bit among a chosen set of rows -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "I" => Fin (dimension k)
local notation "Ar" => Bits (dimension k) → Affine.Body k

local notation "Rows" => Finset (Fin (dimension k))

def excluded (P : Rows) := Finset.univ.filter fun s : Ks ↦ ∀ p ∈ P, s p ≠ true

theorem small (P : Rows) : (excluded k P).card ≤ 2^(N-P.card) := by
  let f : ↥(excluded k P) → NativeHints.Label k P := fun s ↦ record k P s.val
  have hi : Function.Injective f := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    refine Subtype.ext (funext fun i ↦ ?_)
    by_cases he : i ∈ P
    · have h₁ := (Finset.mem_filter.mp hx).2 i he
      have h₂ := (Finset.mem_filter.mp hy).2 i he
      exact (Bool.eq_false_iff.mpr h₁).trans (Bool.eq_false_iff.mpr h₂).symm
    exact congrFun h ⟨i,Finset.mem_compl.mpr he⟩
  simpa only [NativeHints.Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Finset.card_compl,Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem rare (P : Rows) :
    (𝔼 s, if s ∈ excluded k P then (1:ℝ) else 0) ≤ (1/2:ℝ)^P.card :=
  NativeJoint.rare P.card (by simpa using P.card_le_univ) _ (small k P)

theorem select (P : Rows) (g : (Ks) → ℝ) (hg : ∀ s, 0 ≤ g s) (hu : ∀ s, g s ≤ 1)
    {δ : ℝ} (h : ∀ p ∈ P, (𝔼 s, if s p then g s else 0) ≤ δ) :
    (𝔼 s, g s) ≤ (1/2:ℝ)^P.card + P.card * δ := by
  have he (s : Ks) : g s ≤ (if s ∈ excluded k P then 1 else 0) +
      ∑ p ∈ P, if s p then g s else 0 := by
    have hp (p : I) (_ : p ∈ P) : 0 ≤ if s p then g s else 0 := by
      split
      · exact hg s
      exact le_rfl
    split
    · exact (hu s).trans (le_add_of_nonneg_right (Finset.sum_nonneg hp))
    rename_i hs
    simp only [excluded,Finset.mem_filter,Finset.mem_univ,true_and,not_forall,not_not] at hs
    obtain ⟨p,hp',he⟩ := hs
    rw [zero_add]
    simpa only [he,ite_true] using Finset.single_le_sum hp hp'
  refine (Finset.expect_le_expect (fun s _ ↦ he s)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_sum_comm]
  apply add_le_add (rare k P)
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

theorem range (D : offer) (Z : Obs) (u : Ar) (s : Ks) :
    price k D Z u s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top
    probOutput_le_one).trans_eq ENNReal.toReal_one⟩

theorem unit (D : offer) (Z : Obs) (u v : Ar) (s : Ks) :
    |price k D Z u s - price k D Z v s| ≤ 1 := by
  obtain ⟨ha,hb⟩ := range k D Z u s
  obtain ⟨hc,hd⟩ := range k D Z v s
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end

/-! ## A new collection of candidate mask rows at every column -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "W" => width k

local notation "high" => NativeHints.upperPart k Finset.univ
local notation "Order" => Equiv.Perm (Fin (count k))
local notation "D₀" => dimension (atRoot k)

local notation "Rows" => Finset (Fin (dimension k))

def number (k : ℕ) := reach (logWidth k)

def works (D : offer) (σ : Order) (c : Col) (b : ℕ) (p : I) :=
  ∀ j, b ≤ j → j < W → RowColumn.Flat k D c j (row k p (earlier k σ c)) (budget k)

def Allows (D : offer) (σ : Order) :=
  ∀ c i j b, Active k c i j b → ∃ P : Rows,
    number k ≤ P.card ∧ ∀ p ∈ P, works k D σ c b.val p

noncomputable def charge (ε : ℝ) :=
  (1/2:ℝ)^number k + N * (bill k ε + bill k ε)

theorem charge_nn {ε : ℝ} (he : 0 ≤ ε) : 0 ≤ charge k ε := by
  unfold charge bill
  positivity

theorem trial (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k D₀ D ε) (hn : Pivotal.cost k ≤ N)
    {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b) (p : I) (hp : works k D σ c b.val p) :
    (𝔼 s, if s p then |price k D Z (fun x ↦ earlier k σ c x + Pi.single c (high x c)) s -
      price k D Z (earlier k σ c) s| else 0) ≤ bill k ε + bill k ε := by
  obtain ⟨hs,hr⟩ := Pivotal.price_le k hn
  let y := fun s : Ks ↦ if s p then high s c else 0
  have hy (s : Ks) (h : y s ≠ 0) : s p = true ∧ y s = 2^b.val*(-1) := by
    unfold y at h ⊢
    split at h
    · rename_i h'
      rw [ite_eq_left h']
      exact ⟨h',(Pivotal.present k ha (Or.inl rfl) s h).2⟩
    exact (h rfl).elim
  refine le_trans ?_ (RowColumn.pivot k D₀ D p c (earlier k σ c) Z hc
    (b.isLt.le : b.val ≤ W) hp hs hr (-1) y hy)
  refine Finset.expect_le_expect fun s _ ↦ ?_
  cases h : s p <;> simp [RowColumn.price,y,h]

theorem increment (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k D₀ D ε) (h : Allows k D σ)
    (hn : Pivotal.cost k ≤ N) (a : Col) :
    |mass k σ D Z (a.val+1) - mass k σ D Z a.val| ≤ charge k ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (fun _ ↦ false) 0)
  rw [Pivotal.mass,Pivotal.mass,Pivotal.step,← Finset.expect_sub_distrib]
  rcases Pivotal.support k (σ a) with he|⟨i,j,b,ha⟩
  · simp only [earlier,σ.symm_apply_apply,he,Pi.single_zero,add_zero,sub_self,
      Finset.expect_const Finset.univ_nonempty,abs_zero]
    exact charge_nn k hε
  obtain ⟨P,hP,hp⟩ := h _ _ _ _ ha
  have h₁ : (1/2:ℝ)^P.card ≤ (1/2:ℝ)^number k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hP
  have h₂ : (P.card:ℝ) * (bill k ε + bill k ε) ≤ (N:ℝ) * (bill k ε + bill k ε) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using P.card_le_univ))
      (by unfold bill; positivity)
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (add_le_add h₁ h₂))
  have he := select k P _ (fun _ ↦ abs_nonneg _) (unit k D Z _ _)
    (fun p ht ↦ trial k D Z σ hc hn ha p (hp p ht))
  simpa only [earlier,σ.symm_apply_apply] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.RowChoices
