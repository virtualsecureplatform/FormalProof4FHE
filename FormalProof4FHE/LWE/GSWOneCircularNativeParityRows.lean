import FormalProof4FHE.LWE.GSWOneCircularNativeParityBatch

/-! # The active mask rows of a uniform secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativePublic (bump)
open NativeHalf (after applyStep halve roll)
open BooleanRestriction (Short Formula Average bitValue Tape sample)

/-! ## Selectable active rows for each mask column -/

section

variable {n m u b : ℕ}
local notation "Pool" => Fin u × Fin b ↪ Fin n
local notation "SetN" => Finset (Fin n)
local notation "K" => Bits n
local notation "Pos" => Fin m
open BooleanRestriction (block block_size)

def selectRow (p : Pool) (a : Fin u → Fin b) : Fin u ↪ Fin n where
  toFun i := p (i,a i)
  inj' _ _ h := (Prod.mk.inj (p.injective h)).1

def Ready (p : Pool) (s : K) :=
  ∃ a : Fin u → Fin b, ∀ i, s (selectRow p a i) = true

theorem ready_of_hits (p : Pool) (s : K) (h : ∀ i, ∃ r ∈ block p i, s r = true) :
    Ready p s := by
  have he (i : Fin u) : ∃ v : Fin b, s (p (i,v)) = true := by
    obtain ⟨r,hr,hv⟩ := h i
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨v,hv⟩
  choose a ha using he
  exact ⟨a,ha⟩

noncomputable def absent (S : SetN) (s : K) :=
  ∏ i, if i ∈ S then (if s i then (0:ℝ) else 1) else 1

theorem absent_nonneg (S : SetN) (s : K) : 0 ≤ absent S s :=
  Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num

theorem absent_mean (S : SetN) : (𝔼 s, absent S s) = (1/2:ℝ)^S.card := by
  let F := fun i : Fin n ↦ fun v : Bool ↦ if i ∈ S then (if v then (0:ℝ) else 1) else 1
  have he (i : Fin n) : (∑ v, F i v) / 2 = if i ∈ S then (1/2:ℝ) else 1 := by
    by_cases hi : i ∈ S <;> norm_num [F,hi,Fintype.sum_bool]
  calc
    _ = ∏ i, ((∑ v, F i v) / 2) := by
      change (𝔼 s : Bits n, ∏ i, F i (s i)) = _
      rw [Fintype.expect_eq_sum_div_card,← Fintype.prod_sum F,Finset.prod_div_distrib]
      simp
    _ = _ := by simp only [he]; simp

noncomputable def penalty (P : Pos → Pool) (s : K) :=
  ∑ j, ∑ i, absent (block (P j) i) s

theorem penalty_nonneg (P : Pos → Pool) (s : K) : 0 ≤ penalty P s :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ absent_nonneg _ _

theorem mean_penalty (P : Pos → Pool) :
    (𝔼 s, penalty P s) = (m:ℝ)*(u*(1/2:ℝ)^b) := by
  simp [penalty,Finset.expect_sum_comm,absent_mean,block_size]

theorem penalty_ready (P : Pos → Pool) (s : K) (h : penalty P s < 1) (j : Pos) :
    Ready (P j) s := by
  apply ready_of_hits
  intro i
  by_contra! hi
  have hu : absent (block (P j) i) s = 1 := by
    refine Finset.prod_eq_one fun r _ ↦ ?_
    by_cases hr : r ∈ block (P j) i
    · simp [hr,hi r hr]
    · simp [hr]
  apply h.not_ge
  rw [← hu]
  exact (Finset.single_le_sum (f := fun a ↦ absent (block (P j) a) s)
    (fun _ _ ↦ absent_nonneg _ _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun c ↦ ∑ a, absent (block (P c) a) s)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ absent_nonneg _ _) (Finset.mem_univ j))

end

/-! ## Uniform secrets and observers chosen with the secret -/

section

variable {n m u : ℕ} {q : ℕ} {ε : ℝ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
open NativePublic (run)

open NativeHalf (loss applyTop clean whole equivariant even_of_width)
variable [NeZero q] (R t : ℕ)
local notation "µ" => UniformInterval.sample q R t

variable {b : ℕ}
local notation "Pool" => Fin u × Fin b ↪ Fin n

noncomputable def price (n m w u b : ℕ) (ε : ℝ) :=
  bound R t n m w ε + (m:ℝ)*(u*(1/2:ℝ)^b)

theorem run_range (χ : ProbComp Q) (s : K) (Z : Raw) (F : Test) :
    run χ s Z F ∈ Set.Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

theorem averaged {w : ℕ} (hq : q = 2^w) (hw : 0 < w) (hε : 0 ≤ ε) (P : Pos → Pool)
    (Z : K → Raw) (F : K → Test)
    (hf : ∀ s j, offset s (Z s) j ≠ 0 → ∀ a, Quiet j (selectRow (P j) a) ε (F s)) :
    (𝔼 s, |run µ s (Z s) (F s) - run µ s 0 (F s)|) ≤ price R t n m w u b ε := by
  have hb (s : K) : |run µ s (Z s) (F s) - run µ s 0 (F s)| ≤
      bound R t n m w ε + penalty P s := by
    by_cases h : penalty P s < 1
    · refine le_add_of_le_of_nonneg ?_ (penalty_nonneg P s)
      apply batch_bound R t hq hw hε _ _ _ u
      intro j hj
      obtain ⟨a,ha⟩ := penalty_ready P s h j
      exact ⟨_,ha,hf s j hj a⟩
    · have hh := run_range µ s (Z s) (F s)
      have hg := run_range µ s 0 (F s)
      have hp := bound_nonneg R t n m w hε
      exact abs_sub_le_iff.mpr ⟨by linarith [hh.2,hg.1],by linarith [hg.2,hh.1]⟩
  refine (Finset.expect_le_expect fun s _ ↦ hb s).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,mean_penalty]
  exact le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeParity
