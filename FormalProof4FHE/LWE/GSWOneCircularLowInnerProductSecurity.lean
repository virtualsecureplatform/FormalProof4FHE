import FormalProof4FHE.LWE.GSWOneCircularLowInnerProductCharacter

/-! # Privacy of low digits even with an arbitrary private table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LowInnerProduct
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)
open IntervalTriangle (Table signals)

open FirstParity (given)
open TableParity (Tags)

open FixedBlock (fixed clear)

open FixedBlock (Blocks)

/-! ## A uniform bound for every precision with a polynomial number of residues -/

section

variable {k d n : ℕ}
local notation "Ks" => Bits d
local notation "S" => batch (modulus k) d n (width k)
local notation "Tests" => Bits d → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "Block" => Finset (Fin d)
local notation "Reader" => (Fin d → ZMod (modulus k)) → ZMod (modulus k) →
  BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

theorem one (F : Reader) {a : ℕ} (hf : ∀ u z, Mixture S (F u z) a) {ε : ℝ}
    (hs : ∀ G : Tests, (∀ x, Mixture S (G x) a) → TableMoment.second (given χ Z) G ≤ ε)
    (j : ℕ) :
    (𝔼 s, |reveal χ Z F s (j+1) - reveal χ Z F s j|) ≤
      (3 * 2^j:ℝ) * Real.sqrt ε := by
  simp only [change]
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty ?_
  intro u _
  let z := fun s : Ks ↦ binaryEmbed s ⬝ᵥ u
  refine (Finset.expect_le_expect fun s _ ↦ abs_sub _ _).trans ?_
  rw [Finset.expect_add_distrib]
  refine (add_le_add (selected χ Z F hf hs j (j+1) u z)
    (selected χ Z F hf hs j j u z)).trans ?_
  push_cast
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem low (F : Reader) {a : ℕ} (hf : ∀ u z, Mixture S (F u z) a) {ε : ℝ}
    (hs : ∀ G : Tests, (∀ x, Mixture S (G x) a) → TableMoment.second (given χ Z) G ≤ ε)
    (l : ℕ) :
    (𝔼 s, |reveal χ Z F s l - reveal χ Z F s 0|) ≤ (3 * 2^l:ℝ) * Real.sqrt ε := by
  induction l with
  | zero =>
    simp only [sub_self,abs_zero,Finset.expect_const Finset.univ_nonempty]
    positivity
  | succ j ih =>
    refine (Finset.expect_le_expect fun s _ ↦ abs_sub_le _ (reveal χ Z F s j) _).trans ?_
    rw [Finset.expect_add_distrib]
    refine (add_le_add (one χ Z F hf hs j) ih).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem force (U : Block) (f : Ks → ℝ) (hf : ∀ s, 0 ≤ f s) :
    (𝔼 s, f (clear U s)) ≤ (2:ℝ)^U.card * (𝔼 s, f s) := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [show clear (∅ : Block) = id by funext s i; simp [clear],id_eq,
      Finset.card_empty,pow_zero,one_mul,le_refl]
  | @insert i U hi ih =>
    rw [Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by norm_num))
    rw [FixedBlock.split U hi f,Finset.mul_expect]
    refine Finset.expect_le_expect fun s _ ↦ ?_
    linarith only [hf (Prediction.toggle i (clear (insert i U) s))]

theorem fixed (F : Reader) {a : ℕ} (hf : ∀ u z, Mixture S (F u z) a) {ε : ℝ}
    (hs : ∀ G : Tests, (∀ x, Mixture S (G x) a) → TableMoment.second (given χ Z) G ≤ ε)
    (l : ℕ) (U : Block) :
    (𝔼 s, |reveal χ Z F (clear U s) l - reveal χ Z F (clear U s) 0|) ≤
      (2:ℝ)^U.card * ((3 * 2^l:ℝ) * Real.sqrt ε) :=
  (force U (fun s ↦ |reveal χ Z F s l - reveal χ Z F s 0|) (fun _ ↦ abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (low χ Z F hf hs l) (by positivity))

end

/-! ## Low precision inner products with any private table -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "χ" i:arg => narrow (index i)
local notation "Reader" i:arg => (Fin (aux i) → ZMod (modulus (index i))) → ZMod (modulus (index i)) →
  Table i → ProbComp Bool
local notation "regular" => OuterLWE.Secure index aux

def Visible (Z : Tags) (U : Blocks) (L : ℕ → ℕ) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧
      ∀ F : Reader i, (∀ a z, Mixture (signals i) (F a z) (P.eval i)) →
        (𝔼 s, |reveal (χ i) (Z i) F (clear (U i) s) (L i) -
          reveal (χ i) (Z i) F (clear (U i) s) 0|) ≤ δ i

theorem visible {Z : Tags} (hp : TableParity.Private Z) (U : Blocks) (L : ℕ → ℕ)
    (Q T : Polynomial ℕ) (hu : ∀ᶠ i in atTop, 2^(U i).card ≤ Q.eval i)
    (ht : ∀ᶠ i in atTop, 2^(L i) ≤ T.eval i) : Visible Z U L := by
  intro P
  obtain ⟨ε,he,hn⟩ := TableMoment.robust hp P
  have hr : negligible (fun i ↦ ENNReal.ofReal (Real.sqrt (ε i))) :=
    TableMoment.root (fun _ ↦ Real.sqrt_nonneg _) (Eventually.of_forall fun i ↦
      (Real.sq_sqrt (hn i).1).le) he
  refine ⟨_,scaled Q (scaled (3*T) hr),?_⟩
  filter_upwards [hu,ht] with i hi hj
  refine ⟨by positivity,fun F hf ↦ (fixed _ _ F hf (hn i).2 _ _).trans ?_⟩
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast hi
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat]
  exact_mod_cast Nat.mul_le_mul_left 3 hj

theorem logarithmic : ∀ᶠ i in atTop, 2^(FixedBlock.logBlock i).card ≤
    (Polynomial.X+1 : Polynomial ℕ).eval i := by
  refine Eventually.of_forall fun i ↦ ?_
  rw [FixedBlock.logBlock,FixedBlock.card,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact (Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i))

theorem below (Z : Tags) (hp : TableParity.Private Z) :
    Visible Z FixedBlock.logBlock (fun i ↦ CleanSample.bits i + 1) := by
  apply visible hp _ _ _ (4*CleanSample.bound) logarithmic
  exact Eventually.of_forall fun i ↦ by
    rw [Polynomial.eval_mul,Polynomial.eval_ofNat]
    exact CleanSample.small i

theorem ordinary (hl : regular) (U : Blocks) (L : ℕ → ℕ)
    (Q T : Polynomial ℕ) (hu : ∀ᶠ i in atTop, 2^(U i).card ≤ Q.eval i)
    (ht : ∀ᶠ i in atTop, 2^(L i) ≤ T.eval i) : Visible 0 U L :=
  visible (TableParity.ordinary hl) U L Q T hu ht

end

end FormalProof4FHE.LWE.GSWOneCircular.LowInnerProduct
