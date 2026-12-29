import FormalProof4FHE.LWE.GSWOneCircularHintFeaturesWeighted

/-! # Weighted decisions on computed strings in the binary hint comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintFeatures
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Sketch (accept)
open IntervalTriangle (observer)

open PairSyndrome (hint)
open HintBatches (gap)

open HintRank (response)

/-! ## An unnormalized Walsh expansion for arbitrary real decision weights -/

section
variable {l : ℕ}
local notation "A" => Bits l

noncomputable def transform (f : A → ℝ) (r : A) := ∑ x, (Parity.walsh r x : ℝ) * f x

theorem energy (f : A → ℝ) : (𝔼 r, transform f r ^ 2) = ∑ x, f x ^ 2 := by
  have h := SearchFiber.parseval f
  simp only [div_pow,← Finset.sum_div] at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity)]
  unfold transform
  apply mul_right_cancel₀ (by positivity : (Fintype.card (Bits l) : ℝ) ≠ 0)
  simpa only [mul_assoc, sq] using h

theorem expansion (f : A → ℝ) (y : A) :
    f y = 𝔼 r, transform f r * (Parity.walsh r y : ℝ) := by
  unfold transform
  rw [Fintype.expect_eq_sum_div_card, eq_div_iff (by positivity)]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm _ (f _),mul_assoc,← Finset.mul_sum,SearchFiber.orthogonal,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem formula (f : A → ℝ) (y : A) (g : A → ℝ)
    (hg : ∀ r, (Parity.walsh r y : ℝ) = 1 - 2*g r) :
    f y = (𝔼 r, transform f r) + 𝔼 r, -2 * transform f r * g r := by
  rw [expansion f y,← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  rw [hg]
  ring

end

/-! ## Reading an efficient string with a hint-dependent decision rule -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool
local notation "pairSig" => ExtraSample.inputs (FreeSet.index k) (aux k) (Nat.choose (aux k) 2)

theorem weighted_energy {α : Type} [Fintype α] {l : ℕ} {b : ℝ}
    (f : α → Bits l → ℝ) (hf : (𝔼 s, ∑ y, (f s y)^2) ≤ b) :
    (𝔼 s, 𝔼 i, (-2 * transform (f s) i)^2) ≤ 4*b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 4))
  simp only [mul_pow, ← Finset.mul_expect, energy, show (-2:ℝ)^2 = 4 by norm_num]
  exact le_rfl

def Record (D : Both) (a : ℕ) (b : ℝ) :=
  ∀ u : Rows, ∃ (l r : ℕ) (v : Tr × Tr → Bits l) (f : Ks → Bits l → ℝ),
    l * (r+1) ≤ a ∧
    (∀ i, Builds pairSig {fun p ↦ v p i} r) ∧
    (𝔼 s, ∑ y, (f s y)^2) ≤ b ∧
    ∀ s X Y, response k D u s X Y = f s (v (X,Y))

theorem weighted {D : Both} {a : ℕ} {b : ℝ} (h : Record k D a b) :
    Weighted k D a (4*b) := by
  intro u
  obtain ⟨l,r,v,f,hg,hv,hf,he⟩ := h u
  choose z hz hw using MaskComparison.gates v hv
  refine ⟨Bits l,inferInstance,inferInstance,fun i X Y ↦ pure (z i (X,Y)),
    fun s i ↦ -2 * transform (f s) i,fun s ↦ 𝔼 i, transform (f s) i,?_,?_,?_⟩
  · intro i
    refine TableMoment.grow (a := l*(r+1)) ?_ hg
    refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ z i,fun _ ↦ zero_le_one,
      by simp,fun _ ↦ hz i,fun _ ↦ ?_⟩
    simp [Function.uncurry]
  · exact weighted_energy f hf
  intro s
  funext X Y
  rw [he,Pi.add_apply,Pi.add_apply,Finset.expect_apply]
  simp only [Finset.expect_apply,Pi.smul_apply,smul_eq_mul,values]
  exact formula (f s) (v (X,Y)) _ fun i ↦ hw i (X,Y)

end

/-! ## Lists of accepted strings indexed by the dependent hint -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool
local notation "pairSig" => ExtraSample.inputs (FreeSet.index k) (aux k) (Nat.choose (aux k) 2)

def Lists (D : Both) (a : ℕ) (b : ℝ) :=
  ∀ u : Rows, ∃ (l r : ℕ) (v : Tr × Tr → Bits l) (A : Ks → Finset (Bits l)),
    l * (r+1) ≤ a ∧
    (∀ i, Builds pairSig {fun p ↦ v p i} r) ∧
    (𝔼 s, ((A s).card : ℝ)) ≤ b ∧
    ∀ s X Y, response k D u s X Y = if v (X,Y) ∈ A s then 1 else 0

theorem listed {D : Both} {a : ℕ} {b : ℝ} (h : Lists k D a b) : Record k D a b := by
  intro u
  obtain ⟨l,r,v,A,hg,hv,ha,he⟩ := h u
  refine ⟨l,r,v,fun s y ↦ if y ∈ A s then 1 else 0,hg,hv,?_,he⟩
  have hs (s : Ks) : (∑ y, ((if y ∈ A s then 1 else 0 : ℝ))^2) = (A s).card := by
    simp [ite_pow]
  simpa only [hs] using ha

theorem equality {D : Both} {l r : ℕ} (v : Tr × Tr → Bits l)
    (hv : ∀ i, Builds pairSig {fun p ↦ v p i} r)
    (y : Rows → Bits l)
    (hd : ∀ h X Y, accept (D h X Y) = if v (X,Y) = y h then 1 else 0) :
    Lists k D (l*(r+1)) 1 := by
  intro u
  refine ⟨l,r,v,fun s ↦ {y (hint k s u)},le_rfl,hv,?_,?_⟩
  · simp
  intro s X Y
  simp only [response,hd,Finset.mem_singleton]

end

/-! ## Security for weighted averages, real decisions and list matching -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "Both" i:arg => Bits (Nat.choose (aux i) 2) → Table i → Table i → ProbComp Bool

theorem secure (hl : regular) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ D : Both i, Weighted i D (P.eval i) (Q.eval i : ℕ) → gap i D ≤ δ i := by
  obtain ⟨δ,h₀,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl (FirstMask.budget P)
  have he : negligible (fun i ↦ ENNReal.ofReal (Real.sqrt ((Q.eval i : ℕ) * δ i))) :=
    TableMoment.root (fun _ ↦ Real.sqrt_nonneg _)
      (Eventually.of_forall fun i ↦ (Real.sq_sqrt <|
        mul_nonneg (Nat.cast_nonneg _) (h₀ i)).le) (scaled Q hd)
  exact ⟨_,negligible_ofReal_add he he,fun i _ hw ↦ finite i (P := P) hw (hc i)⟩

theorem decisions (hl : regular) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ D : Both i, Record i D (P.eval i) (Q.eval i : ℕ) → gap i D ≤ δ i := by
  obtain ⟨δ,hd,hp⟩ := secure hl P (4*Q)
  refine ⟨δ,hd,fun i D hh ↦ hp i D ?_⟩
  simpa only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] using
    weighted i hh

theorem lists (hl : regular) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ D : Both i, Lists i D (P.eval i) (Q.eval i : ℕ) → gap i D ≤ δ i := by
  obtain ⟨δ,hd,hp⟩ := decisions hl P Q
  exact ⟨δ,hd,fun i D hh ↦ hp i D (listed i hh)⟩

theorem stored (hl : regular) (P Q R' : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hh : ∀ᶠ i in atTop, Weighted i (PairSyndrome.read i (observer i (F i)))
      (Q.eval i) (R'.eval i : ℕ)) :
    DigitSlice.Secure noise F := by
  apply (PairSyndrome.compiled hl P F hf).mpr
  obtain ⟨δ,hd,hp⟩ := secure hl Q R'
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [hh] with i hi
  exact ENNReal.ofReal_le_ofReal (hp i _ hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.HintFeatures
