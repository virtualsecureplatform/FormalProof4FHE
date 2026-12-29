import FormalProof4FHE.LWE.GSWOneCircularBodyLabelsSecurity

/-! # Uniform comparison with many alternative responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseQuantile
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open LabeledProjection (Simulates)
open OuterLWE (value)
open IntervalDepth (residue)
open NativeParity (offset offset_run)
open NativeTag (OnMasks)
open NativeFixedBody (test)

open BodyLabels (reserve)

/-! ## From arbitrary subsets to row quantiles -/

section

variable {S : Type} [Fintype S]
variable {m : ℕ} {ε : ℝ}

/-- The sum of excesses over the mean bound is at most m times that
bound, even if the ambient set is much larger. -/
theorem excess (hm : 0 < m) (hs : m ≤ Fintype.card S) (hε : 0 ≤ ε)
    (f : S → ℝ) (hf : ∀ s, 0 ≤ f s)
    (h : ∀ A : Finset S, A.card = m → (𝔼 s ∈ A, f s) ≤ ε) :
    (∑ s, max (f s - ε) 0) ≤ m * ε := by
  let E := Finset.univ.filter fun s ↦ ε < f s
  have ht : E.card < m := by
    by_contra! hh
    obtain ⟨A,ha,he⟩ := Finset.exists_subset_card_eq hh
    obtain ⟨s,hs⟩ := Finset.card_pos.mp (hm.trans_eq he.symm)
    have hi : ∀ t ∈ A, ε < f t := fun t hp ↦ (Finset.mem_filter.mp (ha hp)).2
    exact (h A he).not_gt (Finset.lt_expect (fun t hp ↦ (hi t hp).le) ⟨s,hs,hi s hs⟩)
  obtain ⟨A,ha,he⟩ := Finset.exists_superset_card_eq ht.le hs
  have hr (s : S) (_ : s ∈ Finset.univ) (hn : s ∉ A) : max (f s - ε) 0 = 0 := by
    exact max_eq_right (sub_nonpos.mpr (le_of_not_gt (fun hg ↦
      hn (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)))))
  rw [← Finset.sum_subset (Finset.subset_univ A) hr]
  have hx := h A he
  rw [Finset.expect_eq_sum_div_card,he,div_le_iff₀ (by positivity),mul_comm] at hx
  exact (Finset.sum_le_sum (fun s _ ↦ max_le (sub_le_self (f s) hε) (hf s))).trans hx

/-- A quantified row score may be supported on a different subset of
columns in each row. No row needs to share a representative. -/
def Supported (m : ℕ) (f : S → S → ℝ) (q : S → ℝ) :=
  ∀ s, m ≤ (Finset.univ.filter fun t ↦ q s ≤ f s t).card

theorem row (hm : 0 < m) (f : S → ℝ) (A : Finset S) (ha : m ≤ A.card)
    {r : ℝ} (hr : ∀ t ∈ A, r ≤ f t) :
    r ≤ ε + (∑ t, max (f t - ε) 0) / m := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (le_max_left _ (0:ℝ))
    (Nat.cast_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (le_max_right _ _)) ?_
  rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  exact (Finset.sum_le_sum (fun t ht ↦ max_le_max (sub_le_sub (hr t ht) le_rfl) le_rfl)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun _ _ _ ↦ le_max_right _ _))

theorem quantile [Nonempty S] (hm : 0 < m) (f : S → S → ℝ) (q : S → ℝ)
    (hq : Supported m f q)
    (he : ∀ t, (∑ s, max (f s t - ε) 0) ≤ m * ε) :
    (𝔼 s, q s) ≤ ε + ε := by
  have ha (s : S) (_ : s ∈ Finset.univ) :=
    row (ε := ε) hm (f s) _ (hq s) (fun _ h ↦ (Finset.mem_filter.mp h).2)
  refine (Finset.expect_le_expect ha).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    add_le_add_iff_left,Fintype.expect_eq_sum_div_card,← Finset.sum_div,Finset.sum_comm]
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum (fun t _ ↦ he t)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end

/-! ## Excess over any affine shift of a fixed mask test -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "fee" => IntervalFifteen.price k
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)
local notation "Gate" P:arg => Polynomial.eval k (NativeFixedBody.budget P)
local notation "m" => 2^reserve k

theorem enough (hr : reserve k ≤ N) : m ≤ Fintype.card Ks := by
  simpa only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    using Nat.pow_le_pow_right (by decide : 0 < 2) hr

theorem energy (A : Finset Ks) (ha : A.card = m) :
    ProjectionTest.Energy k (fun s : ↥A ↦ s.val) (fun _ ↦ ()) d β := by
  have : Nonempty ↥A := by
    rw [Finset.nonempty_coe_sort,← Finset.card_pos,ha]
    positivity
  intro C g' hg
  refine LocalReserve.selection w (fun s : ↥A ↦ BinaryAux.code C s.val)
    (fun j s ↦ g' () j s.val) (fun j ↦ LocalReserve.unit _ (hg () j)
      (fun s : ↥A ↦ s.val) Subtype.val_injective) ?_
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,ha]
  apply (Nat.mul_le_mul_right (2^(2*w)) (Nat.pow_le_pow_left (SeedBudget.sizeBound k) d)).trans
  rw [← pow_mul,← pow_add]
  exact le_rfl

theorem flat (F : offer) (z : Obs) {ε : ℝ} (hf : Simulates k F ε)
    (A : Finset Ks) (ha : A.card = m) :
    (𝔼 s ∈ A, |value k µ F s z - score ideal F|) ≤ fee ε := by
  have : Nonempty ↥A := by
    rw [Finset.nonempty_coe_sort,← Finset.card_pos,ha]
    positivity
  have ht := LabeledProjection.translated_bound k (fun s : ↥A ↦ s.val)
    (fun _ ↦ ()) (energy k A ha) (fun _ ↦ F) (fun _ ↦ hf) (fun _ ↦ z)
  rw [Finset.expect_eq_sum_div_card,Finset.sum_subtype A (p := fun s ↦ s ∈ A) (fun _ ↦ Iff.rfl)]
  simpa only [Fintype.expect_eq_sum_div_card,Fintype.card_coe,IntervalFifteen.price] using ht

theorem affine (hr : reserve k ≤ N) (F : offer) (z : Obs)
    {ε : ℝ} (hf : Simulates k F ε) :
    (∑ s : Ks, max (|value k µ F s z - score ideal F| - fee ε) 0) ≤ ((m:ℕ):ℝ) * fee ε := by
  have he : 0 ≤ ε := (abs_nonneg _).trans (hf (fun _ ↦ false) z)
  have hz : 0 ≤ fee ε := by unfold IntervalFifteen.price FreshEntropy.loss; positivity
  exact excess (by positivity) (enough k hr) hz _ (fun _ ↦ abs_nonneg _) (flat k F z hf)

theorem masks (hr : reserve k ≤ N) (P : Polynomial ℕ) {ε : ℝ}
    (hc : ∀ D : offer, Mixture wire D (Gate P) → Simulates k D ε)
    (p : I) (b : Y) (F : offer) (hf : OnMasks k F (P.eval k)) (x : Y) (z : Obs) :
    (∑ s : Ks, max (|residue k µ p F s (offset s z) b x| - fee ε) 0) ≤ ((m:ℕ):ℝ) * fee ε := by
  obtain ⟨D,u,hd,hx⟩ := hf x
  have he := affine k hr (test k p b u D) z
    (hc _ (NativeFixedBody.gates k P D hd p b u))
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) he
  intro s _
  rw [IntervalDepth.change_test k µ p F D s _ _ _ _ hx,value,offset_run,
    NativeFixedBody.ideal_eq]
  rfl

end

/-! ## The response matrix with a pivot chosen on each row -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "fee" => IntervalFifteen.price k
local notation "Gate" P:arg => Polynomial.eval k (NativeFixedBody.budget P)
local notation "m" => 2^reserve k
local notation "δ" e:arg => ((dimension k:ℝ)*IntervalFifteen.price k e)

/-- Force the masks to have base response b. Read these masks at x.
The extra translation is affine in the true secret. -/
noncomputable def cell (F : offer) (b : Y) (s : Ks) (x : Y) (z : Obs) : ℝ :=
  if h : ∃ p, s p = true then residue k µ h.choose F s (offset s z) b x else 0

theorem scores {A B : Type} (X : ProbComp A) (Y' : ProbComp B)
    (f : A → ProbComp Bool) (g' : B → ProbComp Bool) :
    |score X f - score Y' g'| ≤ 1 := by
  have hu {T : Type} (Z : ProbComp T) (F : T → ProbComp Bool) : score Z F ≤ 1 := by
    unfold score
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hu X f),
     (sub_le_self _ ENNReal.toReal_nonneg).trans (hu Y' g')⟩

theorem cell_unit (F : offer) (b : Y) (s : Ks) (x : Y) (z : Obs) :
    |cell k F b s x z| ≤ 1 := by
  unfold cell
  split
  · rename_i h
    unfold residue
    rw [← NativeFixedBody.ideal_eq k h.choose b x F]
    unfold IntervalDepth.observe NativePublic.run
    exact scores _ _ _ _
  simp

theorem cell_flat (P : Polynomial ℕ) {ε : ℝ}
    (hc : ∀ D : offer, Mixture wire D (Gate P) → Simulates k D ε)
    (b : Y) (F : offer) (hf : OnMasks k F (P.eval k)) (x : Y) (z : Obs)
    (A : Finset Ks) (ha : A.card = m) :
    (𝔼 s ∈ A, |cell k F b s x z|) ≤ δ ε := by
  obtain ⟨D,u,hd,hx⟩ := hf x
  let cost (p : I) (s : Ks) := |residue k µ p F s (offset s z) b x|
  have hh (p : I) (_ : p ∈ Finset.univ) : (𝔼 s ∈ A, cost p s) ≤ fee ε := by
    refine le_trans (le_of_eq (Finset.expect_congr rfl ?_))
      (flat k (test k p b u D) z (hc _ (NativeFixedBody.gates k P D hd p b u)) A ha)
    intro s _
    rw [value,offset_run,NativeFixedBody.ideal_eq]
    exact congrArg abs (IntervalDepth.change_test k µ p F D s _ _ _ _ hx)
  have H := Finset.sum_le_sum hh
  rw [← Finset.expect_sum_comm,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at H
  refine le_trans (Finset.expect_le_expect ?_) H
  intro s _
  have hz (p : I) (_ : p ∈ Finset.univ) : 0 ≤ cost p s := abs_nonneg _
  unfold cell
  split
  · rename_i h
    exact Finset.single_le_sum hz (Finset.mem_univ h.choose)
  rw [abs_zero]
  exact Finset.sum_nonneg hz

theorem selected (hr : reserve k ≤ N) (P : Polynomial ℕ) {ε : ℝ}
    (hc : ∀ D : offer, Mixture wire D (Gate P) → Simulates k D ε)
    (b : Y) (F : offer) (hf : OnMasks k F (P.eval k)) (X : Ks → Y) (Z : Ks → Obs)
    (g' : Ks → ℝ) (hg : Supported m (fun s t ↦ |cell k F b s (X t) (Z t)|) g') :
    (𝔼 s, g' s) ≤ δ ε + δ ε := by
  have h := enough k hr
  obtain ⟨A,_,ha⟩ := Finset.exists_subset_card_eq
    (h.trans (Finset.card_univ (α := Ks)).ge)
  have hz : 0 ≤ δ ε := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (cell_flat k P hc b F hf b 0 A ha)
  exact quantile (by positivity) _ g' hg (fun t ↦ excess (by positivity) h hz _
    (fun _ ↦ abs_nonneg _) (cell_flat k P hc b F hf (X t) (Z t)))

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseQuantile
