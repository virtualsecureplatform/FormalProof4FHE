import FormalProof4FHE.LWE.GSWOneCircularGroupDialogsPaths

/-! # Adaptive discussions of groups of complete columns in the fresh game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupReaders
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
open TFHE.NoiseBounds
open FreshFactors (Separate Uses draw)
open SpareEvents (centeredAt)

open GroupDialogs (collect Local)
open FreshFactors (Same factor_prod)
open ColumnProducts (Factors priorAt Expansion Access)
open ProductLoss (Load omitAt)
open SpareColumns (reject)
open Mini.Remix (atRoot)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## One factor for each group's consistency checks -/

section

variable (k : ℕ)
local notation "Obs" => HelperEntropy.Observation k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

variable {m d : ℕ} {B : ℝ}

variable {L : Type} [Fintype L]

local notation "Pieces" => I → Finset (Fin (count k))
local notation "rangeAt" => Set.Icc (0:ℝ) 1
local notation "observeAt" C:arg => fun i ↦ FreshFactors.Same k (C i)

variable (t : GroupDialogs.Tree (HelperEntropy.Observation k) I)
local notation "paths" => GroupDialogs.Table.Path (GroupDialogs.collect t)

def reply (p : paths) (i : I) (X : Obs) : ProbComp Bool :=
  pure ((collect t).check p i X)

omit [Fintype I] in
theorem decision (p : paths) (i : I) (X : Obs) :
    ac (reply k t p i) X = GroupDialogs.flag ((collect t).check p i X) := by
  cases he : (collect t).check p i X <;> simp [NativeParity.accept,reply,GroupDialogs.flag,he]

omit [Fintype I] in
theorem uses (C : Pieces) (ht : Local (observeAt C) t) (p : paths) (i : I) :
    Uses k (C i) (ac (reply k t p i)) := by
  intro X Z he
  rw [decision,decision,GroupDialogs.fixed t ht p i X Z he]

omit [Fintype I] in
theorem mean (C : Pieces) (hc : Separate k C) (ht : Local (observeAt C) t)
    (g : (rangeAt) → ℝ) (S : Finset I) :
    (𝔼 X, GroupDialogs.total (collect t) g S X) =
      ∑ p, g ((collect t).weight p) * ∏ i ∈ S, priorAt k (reply k t) p i := by
  simp only [GroupDialogs.total,Finset.expect_sum_comm,← Finset.mul_expect]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (g ((collect t).weight p) * ·) ?_
  simp only [← decision,priorAt,UniformCover.average]
  exact factor_prod k (FreshFactors.fair_split k) (FreshFactors.uniform_scales k)
    (Finset.expect_const Finset.univ_nonempty _) hc (uses k t C ht p) S

theorem load (C : Pieces) (hc : Separate k C) (ht : Local (observeAt C) t)
    {b : ℕ} (hb : ∀ i, GroupDialogs.Count i t ≤ b)
    (g : (rangeAt) → ℝ) (hg : ∀ p, g p ≤ 1) :
    ProductLoss.Load (fun p ↦ g ((collect t).weight p)) (priorAt k (reply k t)) ((2:ℝ)^b) := by
  intro i
  unfold ProductLoss.omitAt
  rw [← mean k t C hc ht]
  exact (Finset.expect_le Finset.univ_nonempty
    (fun X _ ↦ GroupDialogs.omitted t i g hg X)).trans
    (pow_le_pow_right₀ (by norm_num) (hb i))

theorem expand_tree (C : Pieces) (hc : Separate k C) (ht : Local (observeAt C) t)
    (hm : Fintype.card I ≤ m) (hd : ∀ i, (C i).card ≤ d)
    {b : ℕ} (hb : ∀ i, GroupDialogs.Count i t ≤ b)
    (g : (rangeAt) → ℝ) (hg : ∀ p, g p ∈ Set.Icc (0:ℝ) 1)
    (F : Raw) (hf : ∀ X, ac F X = GroupDialogs.total (collect t) g Finset.univ X) :
    Expansion k F m d ((2:ℝ)^b) := by
  refine ⟨I,(collect t).Path,inferInstance,inferInstance,inferInstance,
    (fun p ↦ g ((collect t).weight p)),fun _ ↦ C,reply k t,hm,?_,
    load k t C hc ht hb g (fun z ↦ (hg z).2)⟩
  refine ⟨fun _ ↦ (hg _).1,fun _ ↦ hc,uses k t C ht,fun _ ↦ hd,?_⟩
  intro X
  rw [hf]
  simp only [GroupDialogs.total,decision]

theorem bound (C : Pieces) (hc : Separate k C) (ht : Local (observeAt C) t)
    (hm : Fintype.card I ≤ m) (hd : ∀ i, (C i).card ≤ d)
    {b : ℕ} (hb : ∀ i, GroupDialogs.Count i t ≤ b)
    (F : Raw) (hf : ∀ X, ac F X = GroupDialogs.eval t X) :
    Access k F m d ((2:ℝ)^b) := by
  constructor
  · exact expand_tree k t C hc ht hm hd hb Subtype.val (fun z ↦ z.property)
      F (fun X ↦ (hf X).trans (GroupDialogs.answer t X).symm)
  refine expand_tree k t C hc ht hm hd hb (fun z ↦ 1 - z.val) ?_ _ ?_
  · exact fun z ↦ ⟨sub_nonneg.mpr z.property.2,sub_le_self _ z.property.1⟩
  intro X
  rw [SpareColumns.reject_eq,hf,GroupDialogs.complement]

end

/-! ## Adaptive use of every group in the original real and zero experiments -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Cols" => Finset (Fin (count k))
local notation "Obs" => HelperEntropy.Observation k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "offer" => ViewObserver k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

variable {m d : ℕ} {B : ℝ}

variable {L : Type} [Fintype L]

/-- The whole transcript can be long. Only answers by the same group
are added when checking the per-group limit. -/
def Reads (F : Raw) (m d b : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (C : I → Cols) (t : GroupDialogs.Tree (Obs) I),
    Fintype.card I ≤ m ∧ Separate k C ∧ (∀ i, (C i).card ≤ d) ∧
    GroupDialogs.Local (fun i ↦ Same k (C i)) t ∧ (∀ i, GroupDialogs.Count i t ≤ b) ∧
      ∀ X, ac F X = GroupDialogs.eval t X

variable {b : ℕ}

theorem access {F : Raw} (ht : Reads k F m d b) : Access k F m d ((2:ℝ)^b) := by
  obtain ⟨I,_,_,C,t,hm,hc,hd,hl,hb,he⟩ := ht
  exact bound k t C hc hl hm hd hb F he

theorem close (hk : 1 ≤ k) {D : offer} (hr : Reads k (test D) m d b)
    (hf : ColumnProducts.Fits k m N d b) :
    advantage (native k) N (publicSamples k) (fresh k) D ≤ 2 * (1/2:ℝ)^k :=
  ColumnProducts.close k hk hf (access k hr)

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "input" i:arg D:arg =>
  liftObserver (native i) (dimension i) (publicSamples i) D

/-- The limits govern the answers sent by a group. The number of raw bits
in the questions and their computation time are unrestricted. -/
def Eligible (D : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ m d b, ColumnProducts.Fits i m (dimension i) d b ∧
    Reads i (input i (D i)) m d b

theorem statistical (D : ∀ i, ViewObserver i) (ha : Eligible D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply ColumnProducts.statistical D
  filter_upwards [ha] with i hi
  obtain ⟨m,d,b,ht,hf⟩ := hi
  exact ⟨m,d,b,ht,access i hf⟩

def allowanceAt (i : ℕ) := dimension i - 5*(i+1)

theorem available : ∀ᶠ i in atTop, ColumnProducts.Fits i (count i) (dimension i) 1 (allowanceAt i) := by
  filter_upwards [eventually_polynomial_lt rowPolynomial,eventually_ge_atTop 2] with i hm hi
  rw [rowPolynomial_eval] at hm
  refine ⟨hm.le,?_⟩
  have ht : 5*(i+1) ≤ dimension i := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have hh := Nat.pow_le_pow_right (by omega : 0 < i+1) (by decide : 2 ≤ 5)
    nlinarith
  rw [allowanceAt,scale,mul_one]
  omega

theorem single (D : ∀ i, ViewObserver i)
    (ha : ∀ᶠ i in atTop, Reads i (input i (D i)) (count i) 1 (allowanceAt i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply statistical D
  filter_upwards [ha,available] with i hi hm
  exact ⟨_,_,_,hm,hi⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupReaders
