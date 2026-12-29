import FormalProof4FHE.LWE.GSWOneCircularHintBatchesBatch

/-! # Joint security for tests with few distinct values at fixed auxiliary bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintBatches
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
open IntervalTriangle (Table signals)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open ErrorHints (splice)
open IntervalTriangle (observer)

open PairSyndrome (hint positions atCoins related independent)

/-! ## Joint tests whose variation at fixed auxiliary bits has small range -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool
local notation "pairSig" => ExtraSample.inputs (FreeSet.index k) (aux k) (Nat.choose (aux k) 2)
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ

def SmallAt (D : Both) (a : ℕ) :=
  ∀ h, Mixture pairSig (Function.uncurry (D h)) a

/-- At fixed auxiliary bits, each secret gives one of a bounded number
of joint tests. The bound can be much smaller than the total number of hints. -/
def Covers (D : Both) (b : ℕ) :=
  ∀ t : Rows, ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ b ∧
    ∃ (z : Ks → L) (h : L → Rows), ∀ s, D (hint k s t) = D (h (z s))

noncomputable def reference (D : Both) := 𝔼 h, fair (D h)

noncomputable def trueError (D : Both) :=
  𝔼 t, 𝔼 s, |atCoins k s t (hint k s t) D - fair (D (hint k s t))|

noncomputable def randomError (D : Both) :=
  𝔼 t, 𝔼 h, 𝔼 s, |atCoins k s t h D - fair (D h)|

theorem dependent_bound {D : Both} {b : ℕ} {P : Polynomial ℕ} {δ : ℝ}
    (hf : SmallAt k D (P.eval k)) (hb : Covers k D b)
    (hδ : 0 ≤ δ) (hc : cost ((FirstMask.budget P).eval k) δ) :
    trueError k D ≤ b * δ := by
  refine Finset.expect_le Finset.univ_nonempty ?_
  intro t _
  obtain ⟨L,_,hl,z,Ht,he⟩ := hb t
  simp only [atCoins,he]
  exact (fixed_coins k z (fun i ↦ D (Ht i)) t (P := P) (fun i ↦ hf _) hc).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hδ)

theorem random_bound {D : Both} {P : Polynomial ℕ} {δ : ℝ}
    (hf : SmallAt k D (P.eval k)) (hc : cost ((FirstMask.budget P).eval k) δ) :
    randomError k D ≤ δ := by
  refine Finset.expect_le Finset.univ_nonempty fun t _ ↦ Finset.expect_le Finset.univ_nonempty fun h _ ↦ ?_
  simpa only [Fintype.card_unit, Nat.cast_one, one_mul, atCoins] using
    fixed_coins k (fun _ ↦ ()) (fun _ ↦ D h) t (P := P) (fun _ ↦ hf h) hc

theorem true_gap (D : Both) : |related k D - reference k D| ≤ trueError k D := by
  have he : reference k D = 𝔼 s, 𝔼 t, fair (D (hint k s t)) := by
    simp only [PairSyndrome.fresh k _ (fun h ↦ fair (D h)),
      Finset.expect_const Finset.univ_nonempty, reference]
  unfold related
  rw [he,← Finset.expect_sub_distrib]
  unfold trueError
  conv_rhs => rw [Finset.expect_comm]
  simp only [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ ↦ ?_)
  exact Finset.abs_expect_le _ _

theorem random_gap (D : Both) : |independent k D - reference k D| ≤ randomError k D := by
  have he : reference k D = 𝔼 s : Ks, 𝔼 h, 𝔼 _t : Rows, fair (D h) := by
    simp only [Finset.expect_const Finset.univ_nonempty,reference]
  unfold independent randomError
  rw [he]
  conv_rhs =>
    rw [Finset.expect_comm]
    arg 2
    ext
    rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  simp only [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ ↦ ?_)
  exact Finset.abs_expect_le _ _

end

/-! ## Column selection as a zero-gate map at every fixed hint -/

section
variable {k d n : ℕ}
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
variable (χ : ProbComp (ZMod (modulus k)))

variable {m : ℕ} (h : n+n ≤ m)
local notation "w" => width k
local notation "pairSig" => ExtraSample.inputs k d n

theorem wiring (T : Finset (Fin n)) :
    BatchSize pairSig w (fun P ↦ PairSyndrome.choose T P.1 P.2) 0 := by
  constructor
  · intro i c
    by_cases ht : c ∈ T
    · simp only [PairSyndrome.choose, PairSyndrome.columns, of_apply, ite_eq_left ht]
      exact ExtraSample.right.mask i c
    simp only [PairSyndrome.choose, PairSyndrome.columns, of_apply, ite_eq_right ht]
    exact ExtraSample.left.mask i c
  intro c
  by_cases ht : c ∈ T
  · simp only [PairSyndrome.choose, splice, ite_eq_left ht]
    exact ExtraSample.right.body c
  simp only [PairSyndrome.choose, splice, ite_eq_right ht]
  exact ExtraSample.left.body c

end

section
variable (k : ℕ)
local notation "J" => FreeSet.index k
local notation "d" => aux k
local notation "Test" => Table k → ProbComp Bool
local notation "S" => signals k
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool

theorem wire {F : Test} {a : ℕ} (hf : Mixture S F a) :
    SmallAt k (PairSyndrome.read k F) a := by
  intro h
  have he := NativeCoupled.compose _ (bundle (wiring (k := J) («d» := d) (positions k h))) hf
  simp only [mul_zero,zero_add] at he
  exact he

noncomputable def gap (D : Both) := |related k D - independent k D|

theorem bound (D : Both) : gap k D ≤ trueError k D + randomError k D := by
  refine (abs_sub_le _ (reference k D) _).trans (add_le_add (true_gap k D) ?_)
  rw [abs_sub_comm]
  exact random_gap k D

end

/-! ## Security of both slots for readers with few distinct tests along the hint -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "Both" i:arg => Bits (Nat.choose (aux i) 2) → Table i → Table i → ProbComp Bool

theorem costs (hl : regular) (P Q : Polynomial ℕ) :
    ∃ δ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, ∀ D : Both i, SmallAt i D (P.eval i) → randomError i D ≤ δ i ∧
        (Covers i D (Q.eval i) → trueError i D ≤ ε i) := by
  obtain ⟨δ,h₀,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl (FirstMask.budget P)
  exact ⟨δ,_,hd,scaled Q hd,fun i _ hf ↦ ⟨random_bound i (P := P) hf (hc i),
    fun hb ↦ dependent_bound i (P := P) hf hb (h₀ i) (hc i)⟩⟩

theorem secure (hl : regular) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ D : Both i, SmallAt i D (P.eval i) → Covers i D (Q.eval i) → gap i D ≤ δ i := by
  obtain ⟨δ,ε,hd,he,hp⟩ := costs hl P Q
  refine ⟨_,negligible_ofReal_add he hd,fun i D hf hb ↦ ?_⟩
  exact (bound i D).trans (add_le_add ((hp i D hf).2 hb) (hp i D hf).1)

theorem compiled (hl : regular) (P Q : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hb : ∀ᶠ i in atTop, Covers i (PairSyndrome.read i (observer i (F i))) (Q.eval i)) :
    DigitSlice.Secure noise F := by
  apply (PairSyndrome.compiled hl P F hf).mpr
  obtain ⟨δ,hd,hp⟩ := secure hl (NativeTriangle.budget P) Q
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [hb] with i hi
  exact ENNReal.ofReal_le_ofReal (hp i _ (wire i (IntervalTriangle.efficient i P _ (hf i))) hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.HintBatches
