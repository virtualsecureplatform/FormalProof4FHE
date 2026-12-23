import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileFixedTag

/-! # Transferring exterior predictions through the planted experiment -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

variable (p : Strategy k)

def SupportsGuess : Prop := ∀ X, f (save X) = Swap.fallback k ∨ predicts k p (f (save X)) X

def precompose (G : View k → View k) : Strategy k :=
  { p with reader := fun b ↦ p.reader b ∘ G }

theorem preserve_guess (h : SupportsGuess k f p)
    (G : View k → View k) (r : Batch k → Batch k)
    (hr : ∀ x z, z j₀ = 0 → G (save (x + (0,z))) = save (r x + (0,z))) :
    SupportsGuess k (f ∘ G) (precompose k p G) := by
  intro X
  have h0 := hr X 0 rfl
  simp only [Prod.mk_zero_zero,add_zero] at h0
  simp only [Function.comp_apply,h0]
  refine (h (r X)).imp_right ?_
  intro hp
  have eq (a s : Secret k) (i : Idx) :
      G (save (revise k (grid k i) a s X)) = save (revise k (grid k i) a s (r X)) := by
    have hz : residual k (grid k i) a s j₀ = 0 := by
      by_contra hn
      have ht := (support_pair k i a s _ hn).1
      rw [Swap.first,Avoid.touches,Fin.addCases_left] at ht
      contradiction
    have hrev (Y : Batch k) : revise k (grid k i) a s Y = Y + (0,-residual k (grid k i) a s) := by
      exact Prod.ext (add_zero _).symm (sub_eq_add_neg _ _)
    simpa only [hrev]
      using hr X (-residual k (grid k i) a s) (by simp [hz])
  simpa only [predicts,matchesTag,precompose,Function.comp_apply,eq] using hp

theorem guess_edit (h : SupportsGuess k f p) (i : Carry.IndexAt k) :
    SupportsGuess k (Equation.reverse k f i) (precompose k p (Carry.edit k (Carry.roll k i))) := by
  apply preserve_guess k f p h (Carry.edit k (Carry.roll k i))
    (fun x ↦ (x.1,Function.update x.2 j₀ (Carry.roll k i (x.2 j₀))))
  intro x z hz
  simp only [Carry.edit,unpack,readView_storeTranscript,Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,
    add_zero,Pi.add_apply,hz]
  apply congrArg (storeTranscript (native k))
  refine Prod.ext rfl ?_
  funext j
  by_cases he : j = j₀ <;> simp [he,hz]

theorem guess_erase (h : SupportsGuess k f p)
    (a : Option (Fin N)) : SupportsGuess k (Homogeneous.erase k f a) (precompose k p (eraseMap k a)) := by
  cases a with
  | none => exact h
  | some i =>
    apply preserve_guess k f p h (Homogeneous.clear k i)
      (fun x ↦ (x.1 - Kernel.spike k i (x.2 j₀),Function.update x.2 j₀ 0))
    intro x z hz
    simp only [Homogeneous.clear,unpack,readView_storeTranscript,Prod.mk_add_mk,Prod.fst_add,
      Prod.snd_add,add_zero,Pi.add_apply,hz]
    apply congrArg (storeTranscript (native k))
    refine Prod.ext rfl ?_
    funext j
    by_cases he : j = j₀ <;> simp [he,hz]


theorem support_bound (h : SupportsGuess k f p) :
    wins k f ≤ (1/2:ℝ)^k + mass k (predicts k p) := by
  have he : (𝔼 s : Secret k, if Swap.fallback k = s then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
    have hl : k ≤ dimension k := le_trans (show k ≤ depth k by unfold depth scale; nlinarith)
      (depth_le k)
    refine le_trans ?_ (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl)
    rw [Fintype.expect_eq_sum_div_card]
    simp [Secret,Bits,one_div]
  refine le_trans ?_ (add_le_add he (le_refl (mass k (predicts k p))))
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    mass,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [score,chance,← RandomCheck.indicator,expectation_map]
  conv_rhs => lhs; rw [← expectation_const (fixedKey s) (if Swap.fallback k = s then (1:ℝ) else 0)]
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  by_cases hs : f (save X) = s
  · have hh := h X
    rw [hs] at hh
    rcases hh with rfl | hp
    · simp [hs]
      split <;> norm_num
    simp [hs,hp]
    split <;> norm_num
  simp [hs]
  split_ifs <;> norm_num


theorem supported_projected (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (P : ∀ j, Strategy j)
    (hp : ∀ j, Budgeted j (P j) (B.eval j)) (hc : ∀ j, SupportsGuess j (F j) (P j)) :
    negligible (fun j ↦ ENNReal.ofReal (BinaryMatrix.success j (F j))) := by
  apply (BinaryMatrix.equivalent F).mp
  apply (Relation.equivalent F).mp
  apply (Planted.equivalent F).mp
  choose a ha using fun j ↦ Homogeneous.backward j (F j)
  let G := fun j ↦ Homogeneous.erase j (F j) (a j)
  choose i hi using fun j ↦ Equation.choose_reverse j (G j)
  let H := fun j ↦ Equation.reverse j (G j) (i j)
  let V := fun j ↦ precompose j (P j) (eraseMap j (a j))
  let W := fun j ↦ precompose j (V j) (Carry.edit j (Carry.roll j (i j)))
  have hs (j) : SupportsGuess j (H j) (W j) := guess_edit j _ _ (guess_erase j _ _ (hc j) _) _
  have hw (j) : Budgeted j (W j) ((queryPoly (queryPoly (Homogeneous.Gates.budget B))).eval j) := by
    intro b
    refine ⟨(hp j b).1,?_⟩
    intro l
    have hr := erase_reads j (fun _ ↦ (P j).reader b) (a j) (P j).line (hp j b).2 l
    exact Equation.Gates.undo j hr (i j)
  have he : negligible (fun j ↦ ENNReal.ofReal (wins j (H j))) :=
    negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (support_bound j _ _ (hs j)))
      (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
        (exterior_prediction hl _ W hw))
  refine Homogeneous.Gates.transfer (h := fun j ↦ Equation.success j (G j)) ?_ ha
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he (Tangent.Clique.Direct.Flip.Original.size+2))
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [Polynomial.eval_add,Polynomial.eval_ofNat,size_eq,Nat.cast_add,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (hi j hj)


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
