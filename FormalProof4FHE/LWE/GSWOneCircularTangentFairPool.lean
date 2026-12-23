import FormalProof4FHE.LWE.GSWOneCircularTangentFairPair

/-! # Padding the sampled stage to a power of two -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Fair
open BoundedUniform Recycle Restriction Prediction Extrapolate
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWQuadraticPreimage

variable (p : ℕ)
abbrev Ticket (p : ℕ) := Fin (2 ^ ticketWidth (p+1))

def stageIndex (i : Ticket p) : Fin (p+1) :=
  if h : i.val < p+1 then ⟨i.val,h⟩ else 0

theorem padded_mean (f : Fin (p+1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (𝔼 j, f j) ≤ 2 * (𝔼 i : Ticket p, f (stageIndex p i)) := by
  let L := 2 ^ ticketWidth (p+1)
  let e : Fin (p+1) ↪ Ticket p :=
    ⟨Fin.castLE (tickets_lt_capacity (p+1)).le, fun _ _ h ↦ Fin.ext (congrArg (fun i : Ticket p ↦ i.val) h)⟩
  have hsum : (∑ j, f j) ≤ ∑ i, f (stageIndex p i) := by
    have he (j : Fin (p+1)) : stageIndex p (e j) = j := by
      have hj : (e j).val < p+1 := j.isLt
      rw [stageIndex, dite_eq_left hj]
      rfl
    calc
      _ = ∑ i ∈ Finset.univ.map e, f (stageIndex p i) := by simp [he]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ hf _)
  simp only [Fintype.expect_eq_sum_div_card, Ticket, Fintype.card_fin]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : (L:ℝ) ≤ 2 * ((p+1:ℕ):ℝ) := by
    exact_mod_cast capacity_le_twice_tickets (p+1) (by omega)
  exact (mul_le_mul hsum hc (by positivity) (Finset.sum_nonneg fun _ _ ↦ hf _)).trans_eq
    (by ring)

abbrev Tape (q d p : ℕ) := Ticket p × Bits p × Vec q d

def offset {q d : ℕ} (i : Tape q d p) :=
  Path.Initial.draw p (stageIndex p i.1, i.2)

theorem dominated {q d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (a : ℕ)
    (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool) :
    Path.Initial.cost p χ a K ≤ 2 * LearningWithErrors.realAdvantage
      (binary d (d.choose 2 + d.choose 2) χ) (Twin.test a K (offset p)) := by
  let f := fun j : Fin (p+1) ↦ 𝔼 i : Bits p × Vec q d, 𝔼 s : Bits d,
    (Twin.bias χ a K s (Path.Initial.draw p (j,i) + GSWSelfKey.binaryEmbed s))^2
  have he := padded_mean p f (fun _ ↦ Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  rw [Path.Initial.cost, ← Twin.exact_energy, mul_left_comm, ← Twin.exact_energy]
  unfold Twin.energy
  rw [← Finset.univ_product_univ, Finset.expect_product]
  conv_rhs => rw [← Finset.univ_product_univ, Finset.expect_product]
  exact he

variable (k : ℕ)
local notation "N" => Nat.choose (dimension k) 2
local notation "Q" => modulus k
local notation "d" => dimension k
local notation "Raw" j:arg => BatchTranscript (ZMod Q) d j

def coins : ProbComp (Tape Q d p) :=
  pair (drawBits (ticketWidth (p+1))) (pair (ProbComp.sampleIID p bit) (vector k))

theorem coins_law : evalDist (coins p k) = evalDist ($ᵗ Tape Q d p) :=
  pair_law (evalDist_drawBits _) (pair_law (uniform_iid bit_law _) (vector_law k))

def tapeBits := ticketWidth (p+1) + (p*1 + d * scale k ^ 2)

theorem coins_bound : CoinBound (coins p k) (tapeBits p k) :=
  pair_bound (coinBound_drawBits _) (pair_bound (iid bit_bound p) (vector_bound k))

def check (n : ℕ) (T : Raw n → ProbComp Bool) :=
  Twin.run (compare (uniformBatch k n) T)

theorem check_law (n : ℕ) (T T' : Raw n → ProbComp Bool)
    (ht : ∀ x, evalDist (T x) = evalDist (T' x)) (X : Raw (n+n)) :
    evalDist (check k n T X) = evalDist (Twin.check T' X) :=
  compare_law _ _ (uniform_law k n) ht (splitEquiv (ZMod Q) d n n X).1
    (splitEquiv (ZMod Q) d n n X).2

theorem check_bound {t : ℕ} (n : ℕ) (T : Raw n → ProbComp Bool)
    (ht : ∀ x, CoinBound (T x) t) (X : Raw (n+n)) :
    CoinBound (check k n T X) (bits (rawBits k n) t) :=
  compare_bound _ _ (uniform_bound k n) ht (splitEquiv (ZMod Q) d n n X).1
    (splitEquiv (ZMod Q) d n n X).2

def pooled (D : ViewObserver k) (X : Raw (N+N)) : ProbComp Bool := do
  let i ← coins p k
  check k N (Twin.translate (cutoff k) (fun x ↦ realInput k x >>= D) (offset p i)) X

theorem pooled_law (D : ViewObserver k) (X : Raw (N+N)) :
    evalDist (pooled p k D X) =
      evalDist (Twin.test (cutoff k) (Calls.compiled k D) (offset p) X) := by
  unfold pooled Twin.test Color.mix
  rw [evalDist_bind, coins_law, ← evalDist_bind]
  refine evalDist_bind_congr' _ fun i ↦ ?_
  exact check_law k N _ _ (fun _ ↦ real_law k D _) X

theorem pooled_bound {t : ℕ} (D : ViewObserver k) (hd : ∀ v, CoinBound (D v) t)
    (X : Raw (N+N)) :
    CoinBound (pooled p k D X) (tapeBits p k + bits (rawBits k N) (budget.eval k + t)) :=
  coinBound_bind (coins_bound p k) fun _ ↦
    check_bound k N _ (fun _ ↦ coinBound_bind (real_bound k _) hd) X

section
variable {q r m n : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "Batch" j:arg => BatchTranscript (ZMod q) r j
local notation "S" j:arg => LearningWithErrors.distr (binary r j χ)
local notation "U" j:arg => LearningWithErrors.uniformDistr (binary r j χ)

theorem centered (A : Batch n → ProbComp Bool) :
    (LearningWithErrors.realAdvantage (binary r n χ) A)^2 ≤
      4 * delta (S (n+n)) (U (n+n)) (Twin.check A) := by
  have he : delta (S n) (U n) A = 𝔼 s, delta (Twin.fixed χ n s) ($ᵗ Batch n) A := by
    unfold delta score
    rw [probOutput_congr rfl (Joint.fixed χ A),
      BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty, Fintype.expect_eq_sum_div_card,
      show U n = ($ᵗ Batch n) from AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  rw [advantage_eq_boolDistAdvantage, Twin.conditional_square, mul_div_cancel₀ _ (by norm_num)]
  change |delta (S n) (U n) A|^2 ≤ _
  rw [sq_abs, he]
  exact mean_square _

theorem positive {γ : Type} [Fintype γ] [SampleableType γ] (a : ℕ)
    (K : Batch (r.choose 2) → ProbComp Bool) (G : γ → Vec q r) :
    0 ≤ delta (S (r.choose 2+r.choose 2)) (U (r.choose 2+r.choose 2)) (Twin.test a K G) := by
  rw [Twin.test, Color.mix_delta]
  refine Finset.expect_nonneg fun i _ ↦ ?_
  rw [Twin.conditional_square]
  exact div_nonneg (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)

def combine (A : Batch m → ProbComp Bool) (B : Batch n → ProbComp Bool)
    (X : Batch (m+n)) : ProbComp Bool := do
  let i ← drawBits 1
  ![Joint.run (fun x (_ : Batch n) ↦ A x), Joint.run (fun (_ : Batch m) y ↦ B y)] i X

omit [NeZero q] in
theorem combine_bound {t : ℕ} (A : Batch m → ProbComp Bool) (B : Batch n → ProbComp Bool)
    (ha : ∀ x, CoinBound (A x) t) (hb : ∀ y, CoinBound (B y) t) (X : Batch (m+n)) :
    CoinBound (combine A B X) (1+t) := by
  refine coinBound_bind (coinBound_drawBits 1) fun i ↦ ?_
  fin_cases i
  · exact ha (splitEquiv (ZMod q) r m n X).1
  · exact hb (splitEquiv (ZMod q) r m n X).2

theorem combine_eq (A : Batch m → ProbComp Bool) (B : Batch n → ProbComp Bool)
    (ha : 0 ≤ delta (S m) (U m) A) (hb : 0 ≤ delta (S n) (U n) B) :
    2 * LearningWithErrors.realAdvantage (binary r (m+n) χ) (combine A B) =
      delta (S m) (U m) A + delta (S n) (U n) B := by
  let T : Fin 2 → Batch (m+n) → ProbComp Bool :=
    ![Joint.run (fun x (_ : Batch n) ↦ A x), Joint.run (fun (_ : Batch m) y ↦ B y)]
  have hl (x : Batch (m+n)) : evalDist (combine A B x) = evalDist (draw T x) := by
    unfold combine draw
    rw [evalDist_bind, evalDist_drawBits, ← evalDist_bind]
    rfl
  rw [same _ _ _ hl, advantage_eq_boolDistAdvantage]
  change 2 * |delta (S (m+n)) (U (m+n)) (draw T)| = _
  rw [delta_draw, Fin.sum_univ_two]
  simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Joint.left, Joint.right, Nat.cast_ofNat]
  rw [abs_of_nonneg (by positivity)]
  ring

end
end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Fair
