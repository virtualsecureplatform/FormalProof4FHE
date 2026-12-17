import FormalProof4FHE.LWE.GSWOneCircularSwitchSum

/-! # The retained subset comparison for tables close to an affine phase -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near
open GSWQuadraticPreimageGSW GSWGadget Restriction GSWSelfKey GSWSampling Prediction Extrapolate Recycle TFHE.NoiseBounds

section Finite
variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e f : Fin d ⊕ Fin (n-d) ≃ Fin n) (a R rounds : ℕ)
local notation "M" => errorCount g n p
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "Tri" => BatchTranscript (ZMod q) d N
local notation "C" => Core.compiler e a g p
local notation "Wide" => UniformInterval.sample q R rounds

def inputPhase (Z : Tri) (s : Bits d) := Z.2 - vecMul (binaryEmbed s) Z.1

def liftPhase (Z : Tri) : Half := (-(C Z).1,(C Z).2)

omit [NeZero q] in
theorem read_value (s : Bits d) (i j : Fin n) :
    (∀ X : Tri, Product.value (hidden e s) (Core.builder e X 0 i j) = 0) ∨
    ∃ u : Fin N, ∀ X : Tri, Product.value (hidden e s) (Core.builder e X 0 i j) =
      inputPhase X s u := by
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  cases u <;> cases v
  case inl.inl i j =>
    simp only [Core.builder,Equiv.symm_apply_apply,← Core.pad_eq,Core.raised]
    by_cases h : i = j
    · left; simp [Triangle.read,h,Product.value]
    right
    refine ⟨Triangle.slot i j h,fun X ↦ ?_⟩
    simp [Triangle.read,h,Product.value,inputPhase,vecMul,dotProduct,mul_neg,sub_eq_add_neg]
  all_goals left; simp [Core.builder,Product.value]

theorem column (s : Bits d) (c : Fin M) :
    (∀ X : Tri, phase g p (liftPhase g p e a X) s c = 0) ∨
    ∃ (u : Fin N) (j : Fin g.levels), ∀ X : Tri,
      phase g p (liftPhase g p e a X) s c =
        (2:ZMod q)^(j.val-a) * inputPhase X s u := by
  have he (X : Tri) (i : Fin M) : phase g p (liftPhase g p e a X) s i =
      Product.value (hidden e s) (Core.term e X a g p i) := by
    rw [phase,liftPhase,Product.value,← Core.dot_cut]
    simp only [vecMul_neg,sub_neg_eq_add,Pi.add_apply]
    rfl
  simp only [he,Core.term,Product.term]
  refine Fin.addCases (fun _ ↦ ?_) (fun k ↦ ?_) c
  · left; simp [Product.value]
  simp only [Fin.addCases_right,Product.control]
  split
  · left; simp [Product.value]
  next i _ =>
    split
    · left; simp [Product.value]
    let j := (selfKeyPosition n g.levels k).2.2
    by_cases h : j.val < a
    · left; simp [Product.amplify,show (selfKeyPosition n g.levels k).2.2.val < a from h,Product.value]
    have hm (X : Tri) : Product.value (hidden e s)
        (Product.amplify a j.val (Core.builder e X 0 (encryptedIndex g k) i)) =
        (2:ZMod q)^(j.val-a) * Product.value (hidden e s)
          (Core.builder e X 0 (encryptedIndex g k) i) := by
      simp [Product.amplify,h,Product.value,dotProduct_smul,mul_add,smul_eq_mul]
    rcases read_value e s (encryptedIndex g k) i with hz | ⟨u,hu⟩
    · left; intro X; exact (hm X).trans (by rw [hz,mul_zero])
    exact Or.inr ⟨u,j,fun X ↦ (hm X).trans (by rw [hu])⟩

variable (Z : BatchTranscript (ZMod q) d (d.choose 2))
  (H : Bits d → Vec q (d.choose 2)) (χ : ProbComp (ZMod q))

def source : ProbComp Tri := do
  let s ← $ᵗ Bits d
  let r ← ProbComp.sampleIID N χ
  let A ← $ᵗ Table (Vec q d) N
  pure (encode (binaryEmbed s) A (r + H s))

def model := ($ᵗ Bits d) >>= fun s ↦ Reduction.draw (phase g p (liftPhase g p e a Z)) R rounds s 0

/-- Compare to a reference table that can depend on the hidden secret.
Only the induced phase enters the output distribution. -/
def reference (Y : Bits d → Tri) :=
  ($ᵗ Bits d) >>= fun s ↦ Reduction.draw
    (fun t ↦ phase g p (liftPhase g p e a (Y t)) t) R rounds s 0

theorem residual_bound (Y : Bits d → Tri) (T B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ B)
    (s : Bits d) (X : Tri)
    (hx : ∀ i, (LatticeCrypto.centeredRepr (inputPhase X s i - inputPhase (Y s) s i)).natAbs ≤ T) :
    ¬Reduction.bad C (fun t ↦ phase g p (liftPhase g p e a (Y t)) t) B (s,X,0) := by
  rintro ⟨c,hc⟩
  apply hc.not_ge
  have he : Reduction.residual C (fun t ↦ phase g p (liftPhase g p e a (Y t)) t) (s,X,0) =
      phase g p (liftPhase g p e a X) s - phase g p (liftPhase g p e a (Y s)) s := by
    simp only [Reduction.residual,phase,liftPhase,zero_add,vecMul_neg,sub_neg_eq_add]
  rw [he,Pi.sub_apply]
  rcases column g p e a s c with h | ⟨u,j,h⟩
  · rw [h,h,sub_self]
    simpa using (centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le B)
  rw [h,h,← mul_sub]
  refine (centeredRepr_mul_natAbs_le _ _).trans ((Nat.mul_le_mul ?_ (hx u)).trans (hs j))
  simpa using centeredRepr_natCast_natAbs_le (q := q) (2^(j.val-a))

theorem good (T : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ 2 ^ a)
    (s : Bits d) (X : Tri)
    (hx : ∀ i, (LatticeCrypto.centeredRepr (inputPhase X s i - inputPhase Z s i)).natAbs ≤ T) :
    ¬Reduction.bad C (phase g p (liftPhase g p e a Z)) (2^a) (s,X,0) := by
  exact residual_bound g p e a (fun _ ↦ Z) T _ hs s X hx

theorem transport (Y : Bits d → Tri) (T E L B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ B)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E)
    (hb : ∀ s i, (LatticeCrypto.centeredRepr (H s i)).natAbs ≤ 2^a)
    (hl : ∀ s i, (LatticeCrypto.centeredRepr (H s i - inputPhase (Y s) s i)).natAbs ≤ L)
    (ht : E + L ≤ T) :
    tvDist (source H χ >>= generate C R rounds) (reference g p e a R rounds Y) ≤
      Reduction.loss M R rounds (N*(E+2^a) + B) + Recycle.cost N M (Fintype.card (Vec q d)) := by
  simp only [source,reference,bind_assoc,pure_bind]
  apply tvDist_bind_left_le_const'
  intro s
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID N χ) (by simp)]
  apply tvDist_bind_left_le_const
  intro r hr
  have hn (i : Fin N) := hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ r hr i)
  apply real_le C _ R rounds s _ (E+2^a) B
  · exact fun i ↦ (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (hn i) (hb s i))
  intro A
  apply residual_bound g p e a Y T B hs
  intro i
  have he : inputPhase (encode (binaryEmbed s) A (r + H s)) s = r + H s := by
    simp [inputPhase,encode,Recycle.batch]
  rw [he,Pi.add_apply,add_sub_assoc]
  exact (centeredRepr_add_natAbs_le _ _).trans ((Nat.add_le_add (hn i) (hl s i)).trans ht)

theorem distance (T E L : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ 2 ^ a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E)
    (hb : ∀ s i, (LatticeCrypto.centeredRepr (H s i)).natAbs ≤ 2^a)
    (hl : ∀ s i, (LatticeCrypto.centeredRepr (H s i - inputPhase Z s i)).natAbs ≤ L)
    (ht : E + L ≤ T) :
    tvDist (source H χ >>= generate C R rounds) (model g p e a R rounds Z) ≤
      Reduction.loss M R rounds (N*(E+2^a) + 2^a) + Recycle.cost N M (Fintype.card (Vec q d)) := by
  exact transport g p e a R rounds H χ (fun _ ↦ Z) T E L _ hs hχ hb hl ht

variable (D : Observer g n p)

theorem model_score (z : Raw) :
    score (model g p e a R rounds Z) (onHalf g p D e z) =
      affineProbe g p Wide D e z (liftPhase g p e a Z) := by
  unfold affineProbe conditionalScore score model
  rw [bind_assoc,BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Reduction.draw,Reduction.emit,Twin.fixed,bind_assoc,pure_bind,zero_add]
  have he (U : Masks q d M) (y v : Fin M → ZMod q) :
      (U,vecMul (binaryEmbed s) U + v + y) =
        (U,vecMul (binaryEmbed s) U + y) + ((0,v) : Half) :=
    Prod.ext (add_zero _).symm (add_right_comm _ _ _)
  simp only [he,onHalf,Fixed.shifted,pad_sum]
  simp only [add_assoc]

theorem compare (z : Raw) (v : Fin M → ZMod q) {ε : ℝ}
    (hc : Controlled g p e Wide D ε) :
    |affineProbe g p Wide D e (addBody g p e v + z) (liftPhase g p e a Z) -
      affineProbe g p Wide D e z (liftPhase g p e a Z)| ≤ ε := by
  simp only [affineProbe,conditionalScore,affine_score]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  rw [add_left_comm (pad e (liftPhase g p e a Z))]
  exact hc _ (0,v)

theorem bound (T : ProbComp Tri) (hm : 0 < M) {δ ε : ℝ}
    (h : tvDist (T >>= generate C R rounds) (model g p e a R rounds Z) ≤ δ)
    (hc : Controlled g p e Wide D ε) :
    2 * (M:ℝ) * gain g p D e f a R rounds T ≤ (δ + ε) + (δ + ε) := by
  let H := 𝔼 b, 𝔼 B, affineProbe g p Wide D e (exterior g p e b B) (liftPhase g p e a Z)
  have ht (t : ℕ) : |stageAt g p D e f a R rounds T t - H| ≤ δ + ε := by
    unfold stageAt H
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
    refine (abs_sub_le _ (score (model g p e a R rounds Z)
      (onHalf g p D e (offsetAt g p e f b B t))) _).trans (add_le_add ?_ ?_)
    · exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans ((tvDist_bind_right_le _ _ _).trans h)
    rw [model_score]
    exact compare g p e a R rounds Z D _ _ hc
  rw [telescope _ _ _ _ _ _ _ _ _ hm]
  exact (abs_sub_le _ H _).trans (add_le_add (ht 0) ((abs_sub_comm _ _).le.trans (ht M)))

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev Signal (k : ℕ) := Bits (cubic k) → Vec (modulus k) ((cubic k).choose 2)

def Close (k : ℕ) (H : Signal k) : Prop :=
  (∀ s i, (LatticeCrypto.centeredRepr (H s i)).natAbs ≤ 2^cutoff k) ∧
  ∃ Z : Source k, ∀ s i, narrowPrecision k +
    (LatticeCrypto.centeredRepr (H s i - inputPhase Z s i)).natAbs ≤ tolerance k

theorem security {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) (H : ∀ k, Signal k)
    (hH : ∀ᶠ k in Filter.atTop, Close k (H k)) :
    negligible (fun k ↦ ENNReal.ofReal (measured k (D k) (source (H k) (narrow k)))) := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  have hv := Core.hash_negligible enough
    (fun k ↦ Fintype.card (Vec (modulus k) (cubic k))) (by
      intro k
      simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _))
  have hn := negligible_ofReal_add (negligible_ofReal_add (Core.flood_negligible Block.fits) hv) hε
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn hn)
  filter_upwards [Filter.eventually_ge_atTop 7,hH] with k hk hh
  obtain ⟨hb,Z,hz⟩ := hh
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < count k := by unfold count errorCount publicSamples; omega
  have hp : 1 ≤ 2 * (count k:ℝ) := by
    have : 1 ≤ (count k:ℝ) := by exact_mod_cast hm
    linarith
  have hn' : 0 ≤ measured k (D k) (source (H k) (narrow k)) := abs_nonneg _
  refine (le_mul_of_one_le_left hn' hp).trans ?_
  apply bound _ _ _ _ _ _ _ Z _ _ hm
  · apply distance _ _ _ _ _ _ _ _ _ (tolerance k) (narrowPrecision k)
      (tolerance k - narrowPrecision k) (Product.scale_bound k (by omega))
      (narrow_support_bound k) hb
    · intro s i
      have := hz s i
      omega
    have := SingleScale.tolerance_bound k hk
    omega
  intro x u
  exact h k _ (hd k) (left k) (fun _ ↦ x) (fun _ ↦ u) (fun _ ↦ ⟨0,by simp⟩)

theorem affine {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) (Z : ∀ k, Source k)
    (hb : ∀ᶠ k in Filter.atTop, ∀ s i,
      (LatticeCrypto.centeredRepr (inputPhase (Z k) s i)).natAbs ≤ 2^cutoff k) :
    negligible (fun k ↦ ENNReal.ofReal
      (measured k (D k) (source (inputPhase (Z k)) (narrow k)))) := by
  apply security hl D hd
  filter_upwards [Filter.eventually_ge_atTop 7,hb] with k hk h
  refine ⟨h,Z k,fun s i ↦ ?_⟩
  rw [sub_self]
  have hz : (LatticeCrypto.centeredRepr (0 : ZMod (modulus k))).natAbs ≤ 0 := by
    simpa using centeredRepr_natCast_natAbs_le (q := modulus k) 0
  have := SingleScale.tolerance_bound k hk
  omega

theorem ordinary {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal (measured k (D k) (source (0 : Signal k) (narrow k)))) := by
  have hz (k : ℕ) : inputPhase (0 : Source k) = (0 : Signal k) := by
    funext s
    simp [inputPhase]
  simp_rw [← hz]
  apply affine hl D hd
  filter_upwards with k
  intro s i
  rw [hz]
  simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (Nat.zero_le (2^cutoff k))

def low (k : ℕ) := scale k ^ 2 - 4 * scale k - 1

theorem room (k : ℕ) (hk : 8 ≤ k) :
    narrowPrecision k + 2 ^ low k ≤ tolerance k := by
  have h : 9 ≤ scale k := by unfold scale; omega
  have hh : 9 * scale k ≤ scale k ^ 2 := by nlinarith
  have hn : narrowPrecision k ≤ 2 ^ low k := by
    calc
      _ ≤ (2 ^ scale k) ^ 4 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (scale k * 4) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold low; omega)
  refine (Nat.add_le_add_right hn _).trans ?_
  rw [← two_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold low; omega)

theorem quadratic {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (w : ℕ → ℕ) (hw : ∀ᶠ k in Filter.atTop, w k ≤ low k) :
    negligible (fun k ↦ ENNReal.ofReal
      (measured k (D k) (Triangle.source (w k) (narrow k) (cubic k)))) := by
  refine security hl D hd (fun k ↦ Triangle.signal (w k)) ?_
  filter_upwards [Filter.eventually_ge_atTop 8,hw] with k hk hwk
  have hs (s : Bits (cubic k)) (i : Triangle.Index (cubic k)) :
      (LatticeCrypto.centeredRepr (Triangle.signal (q := modulus k) (w k) s i)).natAbs ≤
        2^low k := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hwk)
    unfold Triangle.signal
    split
    · rw [LatticeCrypto.centeredRepr_natAbs_neg]
      simpa using centeredRepr_natCast_natAbs_le (q := modulus k) (2 ^ w k)
    simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (Nat.zero_le (2^w k))
  refine ⟨fun s i ↦ (hs s i).trans
    (Nat.pow_le_pow_right (by decide) (by unfold low cutoff; omega)),0,fun s i ↦ ?_⟩
  simpa [inputPhase] using (Nat.add_le_add_left (hs s i) (narrowPrecision k)).trans (room k hk)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near
