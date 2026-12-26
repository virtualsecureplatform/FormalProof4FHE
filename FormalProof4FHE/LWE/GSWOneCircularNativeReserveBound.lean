import FormalProof4FHE.LWE.GSWOneCircularNativeReserveCells

/-! # Security from typical cell sizes and communication within each cell -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeReserve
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

open NativePad (length base hint test rate Test Efficient)
open NativeUnit (unitAt)
open LeftoverHash (binarySubsetSum)
open NativeDouble (free same label response table)
open NativeHints (reserve)
open NativeBias (uniform_average)
open Mini.Remix (atRoot smaller)

/-! ## Communication within each cell of the hint -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Kp" => Bits (length k)
local notation "Obs" => HelperEntropy.Observation k
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Budget" => NativeHints.budget k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
variable {L : Type} [Fintype L]
local notation "Partition" => (Cmat) → (V) → L

/-- After disclosing p, at most 2^b real products suffice per cell.
The coefficients on the left may use the entire marked batch. -/
def Factors (b : ℕ) (p : Partition) (F : Test k) :=
  ∃ (J : Type) (_ : Fintype J) (A : (Cmat) → L → Obs → J → ℝ)
    (B : (Cmat) → J → (V) → ℝ), Fintype.card J ≤ 2^b ∧
    ∀ C h X, label k F C h X = ∑ j, A C (p C h) X j * B C j h

omit [Fintype L] in
theorem summary {J : Type} [Fintype J] {b : ℕ} (p : Partition) (F : Test k)
    (a : (Cmat) → (V) → J) (ha : Fintype.card J ≤ 2^b)
    (f : (Cmat) → L → J → Obs → ℝ)
    (hf : ∀ C h X, label k F C h X = f C (p C h) (a C h) X) :
    Factors k b p F := by
  refine ⟨J,inferInstance,fun C l X j ↦ f C l j X,fun C j h ↦ if j = a C h then 1 else 0,
    ha,fun C h X ↦ ?_⟩
  simp [hf]

omit [Fintype L] in
theorem protocol {b r : ℕ} (p : Partition) (F : Test k) (hr : r ≤ 2^b)
    (f : (Cmat) → L → Obs → (V) → ℝ) (hf : ∀ C h X, label k F C h X = f C (p C h) X h)
    (hc : ∀ C l, Mask.Protocol r (f C l)) :
    Factors k b p F := by
  choose A B h using fun C l ↦ (hc C l).expand
  exact ⟨Fin r,inferInstance,A,fun C j y ↦ B C (p C y) j y,by simpa using hr,
    fun C y X ↦ (hf C y X).trans (h C _ _ _)⟩

noncomputable def trim (b : ℕ) (p : Partition) (F : Test k) (t : Kp) (C : Cmat) : Scores :=
  fun X s ↦ if p C (hint k C t s) ∈ large k b p C (binarySubsetSum C t)
    then response k F X t C (hint k C t s) else 0

theorem trim_bound (b : ℕ) (p : Partition) (F : Test k) (t : Kp) (C : Cmat)
    (X : Obs) (s : Ks) : |trim k b p F t C X s| ≤ 1 := by
  unfold trim
  split
  · exact NativeDouble.response_bound k F _ _ _ _
  simp

theorem trim_error (b : ℕ) (p : Partition) (F : Test k) (t : Kp) (C : Cmat)
    (X : Obs) (s : Ks) :
    |response k F X t C (hint k C t s) - trim k b p F t C X s| ≤
      lost k b p C (binarySubsetSum C t) s := by
  unfold trim lost
  rw [show binarySubsetSum C t + binaryEmbed s = hint k C t s by rfl]
  split
  · simp
  rw [sub_zero]
  exact NativeDouble.response_bound k F _ _ _ _

theorem trim_rank {b : ℕ} {p : Partition} (F : Test k) (hf : Factors k b p F)
    (t : Kp) (C : Cmat) :
    (Matrix.of (trim k b p F t C)).rank ≤ Budget := by
  obtain ⟨J,hJ,A,B,hb,he⟩ := hf
  let S := large k b p C (binarySubsetSum C t)
  let z := NativePad.markBatch k (NativePad.masked k t)
  let a := fun (X : Obs) (l : ↥S × J) ↦ A C l.1.val (X+z) l.2
  let d := fun (l : ↥S × J) (s : Ks) ↦ if l.1.val = p C (hint k C t s)
    then B C l.2 (hint k C t s) else 0
  refine (NativeProtocol.factor_rank _ a d ?_).trans ?_
  swap
  · rw [Fintype.card_prod,Fintype.card_coe]
    exact (Nat.mul_le_mul_left _ hb).trans (large_card k b p C _)
  intro X s
  have hu : response k F X t C (hint k C t s) =
      ∑ j, A C (p C (hint k C t s)) (X+z) j * B C j (hint k C t s) :=
    he C (hint k C t s) (X+z)
  rw [Fintype.sum_prod_type]
  simp only [a,d,mul_ite,mul_zero,← Finset.ite_sum_zero]
  by_cases hl : p C (hint k C t s) ∈ S
  · let l : ↥S := ⟨_,hl⟩
    rw [trim,ite_eq_left hl,hu]
    rw [Finset.sum_eq_single l]
    · simp [l]
    · intro i _ hi
      rw [ite_eq_right (fun h ↦ hi (Subtype.ext h))]
    · simp
  rw [trim,ite_eq_right hl]
  symm
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hh : i.val ≠ p C (hint k C t s) := fun h ↦ hl (h ▸ i.property)
  rw [ite_eq_right hh]

end

/-! ## Averaging the rank bound after discarding rare cells -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Kp" => Bits (length k)
local notation "Obs" => HelperEntropy.Observation k
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "scaleOK" => (atRoot k ≤ k)
local notation "Budget" => NativeHints.budget k
local notation "Wide" => ((k+1)^5 ≤ HelperEntropy.remaining k)
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "Pairs" => Bits (length k) × (Cmat)
local notation "toll" => NativeHints.loss k
variable {L : Type} [Fintype L]
local notation "Partition" => (Cmat) → (V) → L

open NativeDouble (discrepancy dependent independent independent_eq control interaction)

noncomputable def kept (b : ℕ) (p : Partition) (F : Test k) : Scores :=
  fun X s ↦ 𝔼 t, 𝔼 C, trim k b p F t C X s

theorem kept_low {b : ℕ} {p : Partition} (F : Test k) (hf : Factors k b p F) :
    NativeProtocol.Approx (kept k b p F) Budget 0 := by
  let q := fun _ : Pairs ↦ 1 / (Fintype.card (Pairs) : ℝ)
  refine ⟨Pairs,inferInstance,q,fun i ↦ trim k b p F i.1 i.2,fun _ ↦ by unfold q; positivity,?_,
    fun _ ↦ trim_rank k F hf _ _,fun _ ↦ trim_bound k b p F _ _,?_⟩
  · simp only [q,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div]
    exact div_self (by positivity)
  intro X s
  have ht : (∑ i, q i * trim k b p F i.1 i.2 X s) = 𝔼 i : Pairs, trim k b p F i.1 i.2 X s := by
    rw [Fintype.expect_eq_sum_div_card]
    unfold q
    rw [← Finset.mul_sum,one_div,div_eq_inv_mul]
  rw [ht,NativePad.avg_prod (X := Kp) (Y := (Cmat)),kept,sub_self,abs_zero]

theorem kept_bound (hk : scaleOK) (hs : Wide) {b : ℕ} {p : Partition}
    (F : Test k) (hf : Factors k b p F) :
    |discrepancy k hk (kept k b p F)| ≤ toll := by
  rw [discrepancy,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (control k hk _ (fun c x e ↦ ?_))
  simpa only [zero_add] using NativeHybrid.approx_cost k hs NativeBias.dither
    (fun T z ↦ NativeBias.simulate k hk c x T e z) _ (kept_low k F hf)

noncomputable def chance (b : ℕ) (p : Partition) (s : Ks) :=
  𝔼 t : Kp, 𝔼 C : (Cmat), lost k b p C (binarySubsetSum C t) s

theorem kept_close (b : ℕ) (p : Partition) (F : Test k) (X : Obs) (s : Ks) :
    |table k F X s - kept k b p F X s| ≤ chance k b p s := by
  rw [NativeDouble.table,kept,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun t _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le_expect fun C _ ↦ trim_error k b p F t C X s)

theorem compare (hk : scaleOK) (b : ℕ) (p : Partition) (F : Test k) :
    |discrepancy k hk (table k F) - discrepancy k hk (kept k b p F)| ≤
      (𝔼 s, chance k b p s) + 𝔼 s, chance k b p s := by
  rw [discrepancy,discrepancy,sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
    exact NativeBias.iid_average (NativeDouble.model k hk s) _ _
      (fun X _ ↦ kept_close k b p F X s)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  rw [independent_eq,independent_eq]
  exact NativeBias.iid_average _ _ _ (fun X _ ↦ kept_close k b p F X s)

theorem interaction_bound (hk : scaleOK) (hs : Wide) {b : ℕ} {p : Partition}
    {η : ℝ} (hp : (𝔼 s, chance k b p s) ≤ η) (F : Test k) (hf : Factors k b p F) :
    |interaction k F| ≤ ((η + η) + toll) + toll := by
  rw [interaction,dite_eq_left hk,show NativeDouble.centered k F =
    table k F - (fun X _ ↦ NativeDouble.marginal k F X) from rfl,NativeDouble.subtract]
  refine (abs_sub _ _).trans (add_le_add ?_ (NativeDouble.no_hint k hk hs F))
  have hh := (compare k hk b p F).trans (add_le_add hp hp)
  simpa only [sub_zero] using (abs_sub_le (discrepancy k hk (table k F))
    (discrepancy k hk (kept k b p F)) 0).trans (add_le_add hh (by
      rw [sub_zero]
      exact kept_bound k hk hs F hf))

def Covered (F : Test k) (η : ℝ) :=
  ∃ (L : Type) (_ : Fintype L) (p : (Cmat) → (V) → L) (b : ℕ),
    Factors k b p F ∧ (𝔼 s, chance k b p s) ≤ η

def Keeps (F : Test k) :=
  ∃ (L : Type) (_ : Fintype L) (p : (Cmat) → (V) → L) (b : ℕ), Factors k b p F ∧ Leaves k b p

theorem smooth_secure (hl : Hard dimension) (P : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : Efficient F P) (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Covered i (F i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (NativeDouble.sample i id) (F i) - score ($ᵗ (NativePad.Sample i)) (F i)|) := by
  apply (NativeDouble.raw_iff hl P F hf).mpr
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add (negligible_ofReal_add hη hη) NativeHints.loss_small)
    NativeHints.loss_small)
  filter_upwards [smaller,HelperEntropy.space,h] with i hi hs ha
  obtain ⟨_,_,_,_,hb,hc⟩ := ha
  exact ENNReal.ofReal_le_ofReal (interaction_bound i hi hs hc (F i) hb)

theorem secure (hl : Hard dimension) (P : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : Efficient F P) (h : ∀ᶠ i in atTop, Keeps i (F i)) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (NativeDouble.sample i id) (F i) - score ($ᵗ (NativePad.Sample i)) (F i)|) := by
  apply smooth_secure hl P F hf _ (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [eventually_ge_atTop 4,h] with i hi ha
  obtain ⟨L,hL,p,b,hf,hp⟩ := ha
  exact ⟨L,hL,p,b,hf,lost_bound i hi p hp⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeReserve
