import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackPointGap

/-! # Adaptive evaluation of the verified response -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Point
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds combine)

inductive Tree (n : ℕ) : ℕ → Type where
  | leaf (b : Bool) : Tree n 0
  | ask {m} (a : Bits n) (next : Bits n → Tree n m) : Tree n (m+1)

variable {n m : ℕ}

def run (g : Bits n → Bits n) : {m : ℕ} → Tree n m → Bool
  | _, .leaf b => b
  | _, .ask a next => run g (next (g a))

def path : {m : ℕ} → Tree n m → Fin m → Bits n
  | _, .leaf _ => Fin.elim0
  | _, .ask a next => Fin.cases a (path (next (Eliminate.origin n)))

theorem same (g : Bits n → Bits n) (t : Tree n m)
    (h : ∀ i, g (path t i) = Eliminate.origin n) :
    run g t = run (fun _ ↦ Eliminate.origin n) t := by
  induction t with
  | leaf => rfl
  | ask a next ih =>
    have ha : g a = Eliminate.origin n := h 0
    rw [run,run,ha]
    exact ih _ (fun i ↦ h i.succ)

variable (f : Guess k) (A : View k → Tree (dimension k) m)

noncomputable def changeBit (x : Sample k) : ℝ :=
  if run (step k (orient k) (gate k f) (save x.2)) (A (save x.2)) =
      run (fun _ ↦ Eliminate.origin N) (A (save x.2)) then 0 else 1

def guess (i : Fin m) : Guess k := fun v ↦ path (A v) i

theorem adaptive (hk : 2 ≤ k) :
    expectation (source k) (changeBit k f A) ≤
      (1/2:ℝ)^k + ∑ i, Plain.chance k (guess k A i) := by
  let H := fun i (x : Sample k) ↦ if guess k A i (save x.2) = x.1 then (1:ℝ) else 0
  have he : (∑ i, Plain.chance k (guess k A i)) =
      expectation (source k) (fun x ↦ ∑ i, H i x) := by
    have hh (i) : Plain.chance k (guess k A i) = expectation (source k) (H i) := by
      unfold Plain.chance Plain.score source
      apply congrArg (expectation _)
      funext x
      rw [Correction.output]
    simp only [hh,expectation,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  apply le_trans _ (add_le_add (sound k hk) le_rfl)
  rw [← expectation_add]
  unfold expectation
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ support (source k)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ H i x := by unfold H; split <;> norm_num
    have ht := Finset.sum_nonneg hn
    unfold changeBit bad
    by_cases hs : Sound k x
    · rw [ite_eq_left hs,zero_add]
      by_cases ha : ∃ i, guess k A i (save x.2) = x.1
      · obtain ⟨i,hi⟩ := ha
        apply le_trans _ (Finset.single_le_sum hn (Finset.mem_univ i))
        simp only [H,hi,↓reduceIte]
        split <;> norm_num
      push Not at ha
      apply le_trans _ ht
      rw [ite_eq_left (same _ _ (fun i ↦ by
        rw [pointwise k hk f x hx hs,ite_eq_right (fun h ↦ ha i h.1)]))]
    rw [ite_eq_right hs]
    split <;> linarith
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem queries (hl : Hard dimension) (F : ∀ j, Guess j) (L P : Polynomial ℕ)
    (T : ∀ j, View j → Tree (dimension j) (L.eval j + 1))
    (ht : ∀ j i a, Builds (wires j) {fun v ↦ guess j (T j) i v a} (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (changeBit j (F j) (T j)))) := by
  let score := fun j i ↦ Plain.chance j (guess j (T j) i)
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ (score j) Finset.univ_nonempty
  have hs := Plain.secure hl P (fun j ↦ guess j (T j) (a j)) (fun j ↦ ht j _)
  have hb : negligible (fun j ↦ ENNReal.ofReal (∑ i, score j i)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hs (L+1))
    intro j
    apply (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum (ha j))).trans
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
      Polynomial.eval_add,Polynomial.eval_one]
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hb)
  filter_upwards [Filter.eventually_ge_atTop 2] with j hj
  exact ENNReal.ofReal_le_ofReal (adaptive j (F j) (T j) hj)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Point
