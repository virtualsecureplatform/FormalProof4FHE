import FormalProof4FHE.LWE.GSWOneCircularMaskCellSuffix

/-! # Relative gains along a path of fixed affine corrections -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Relative
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment Arithmetic Shared.Compose

section Finite
variable {q d m : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (F : Recycle.Vec q (d.choose 2) → Bits d × BatchTranscript (ZMod q) d m → ℝ)
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "H" => Shared.Compose.energy a χ F

def Best (S : Finset (Fin d)) (L : Tri) (i : Fin d) (b : Bool) : Prop :=
  i ∉ S ∧ ∀ j ∉ S, ∀ c, H (insert j S) (L + patch a S j c) ≤
    H (insert i S) (L + patch a S i b)

theorem best_exists (S : Finset (Fin d)) (L : Tri) (hs : S.card < d) :
    ∃ i b, Best a χ F S L i b := by
  classical
  let T := (Finset.univ.filter fun i ↦ i ∉ S) ×ˢ (Finset.univ : Finset Bool)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S) (t := Finset.univ) (by simpa using hs)
  have ht : T.Nonempty := ⟨(j,false),by simp [T,hj]⟩
  obtain ⟨⟨i,b⟩,hi,hb⟩ := Finset.exists_max_image T
    (fun x ↦ H (insert x.1 S) (L + patch a S x.1 x.2)) ht
  exact ⟨i,b,by simpa [T] using hi,fun j hj c ↦ hb (j,c) (by simp [T,hj])⟩

theorem half (pos : ∀ v x, 0 ≤ F v x) (S : Finset (Fin d)) (L : Tri)
    (i : Fin d) (b : Bool) (hb : Best a χ F S L i b) :
    H S L ≤ 2 * H (insert i S) (L + patch a S i b) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hb.2 i hb.1 true) (hb.2 i hb.1 false))
  unfold Shared.Compose.energy
  rw [← expectation_add]
  apply Span.mono_E
  intro x
  unfold branchValue
  rw [Shared.Compose.step a S i x.1 L]
  cases x.1 i
  · exact le_add_of_nonneg_left (pos _ _)
  · exact le_add_of_nonneg_right (pos _ _)

/-- Every fixed correction would lose more than a 1/(s+2) fraction. -/
def Large (δ : ℝ) (S : Finset (Fin d)) (L : Tri) : Prop :=
  δ < H S L ∧ ∀ i ∉ S, ∀ b, H S L < (S.card + 2 : ℝ) * gain a χ F S L i b

theorem retain (δ : ℝ) (S : Finset (Fin d)) (L : Tri) (i : Fin d) (b : Bool)
    (hb : Best a χ F S L i b) (hh : δ < H S L) (hg : ¬ Large a χ F δ S L) :
    (S.card + 1 : ℝ) * H S L ≤ (S.card + 2 : ℝ) * H (insert i S) (L + patch a S i b) := by
  unfold Large at hg
  push Not at hg
  obtain ⟨j,hj,c,hc⟩ := hg hh
  have he : gain a χ F S L j c = H S L - H (insert j S) (L + patch a S j c) := by
    linarith only [split_gain a χ F S L j c]
  rw [he] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb.2 j hj c) (by positivity : 0 ≤ (S.card + 2 : ℝ)))
  linarith

/-- A path follows maximizing choices. The last index counts a selected subset
of the stages with large relative loss. -/
inductive Path (l : ℕ) (δ : ℝ) : Finset (Fin d) → Tri → ℕ → Prop
  | stop (S L) : Path l δ S L 0
  | next {S L i b u} (hs : S.card < l) (hb : Best a χ F S L i b)
      (tail : Path l δ (insert i S) (L + patch a S i b) u) : Path l δ S L u
  | count {S L i b u} (hs : S.card < l) (hb : Best a χ F S L i b)
      (bad : Large a χ F δ S L)
      (tail : Path l δ (insert i S) (L + patch a S i b) u) : Path l δ S L (u+1)


theorem path_bound (pos : ∀ v x, 0 ≤ F v x) (l : ℕ) (hl : l ≤ d)
    (δ β : ℝ) (hp : 0 ≤ β) (hd : δ ≤ β)
    (base : ∀ S : Finset (Fin d), l ≤ S.card → ∀ L : Tri, H S L ≤ β)
    (h : ℕ) (hn : ¬ Path a χ F l δ ∅ 0 (h+1)) :
    H ∅ 0 ≤ 2^h * (l+1 : ℝ) * β := by
  have low (S : Finset (Fin d)) (L : Tri) (u : ℕ) (hk : S.card ≤ l) (hsmall : H S L ≤ β) :
      (S.card+1 : ℝ) * H S L ≤ 2^u * (l+1 : ℝ) * β := by
    refine (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (S.card + 1 : ℝ))).trans
      (mul_le_mul_of_nonneg_right ?_ hp)
    exact le_trans (by exact_mod_cast (show S.card + 1 ≤ l + 1 by omega))
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  have aux (k : ℕ) (S : Finset (Fin d)) (hk : S.card + k = l) (L : Tri)
      (u : ℕ) (ho : ¬ Path a χ F l δ S L (u+1)) :
      (S.card+1 : ℝ) * H S L ≤ 2^u * (l+1 : ℝ) * β := by
    induction k generalizing S L u with
    | zero => exact low S L u (by omega) (base S (by omega) L)
    | succ k ih =>
      by_cases ht : H S L ≤ δ
      · exact low S L u (by omega) (ht.trans hd)
      obtain ⟨i,b,hb⟩ := best_exists a χ F S L (by omega)
      have he := Finset.card_insert_of_notMem hb.1
      have recBound (w : ℕ)
          (hw : ¬ Path a χ F l δ (insert i S) (L + patch a S i b) (w+1)) :
          (S.card+2 : ℝ) * H (insert i S) (L + patch a S i b) ≤ 2^w * (l+1 : ℝ) * β := by
        have h₁ := ih (insert i S) (by omega) (L + patch a S i b) w hw
        rw [he,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at h₁
        exact h₁
      by_cases hg : Large a χ F δ S L
      · cases u with
        | zero => exact False.elim (ho (.count (by omega) hb hg (.stop _ _)))
        | succ u =>
          have hh := recBound u (fun htail ↦ ho (.count (by omega) hb hg htail))
          have hpos : 0 ≤ H (insert i S) (L + patch a S i b) := by
            unfold Shared.Compose.energy expectation
            exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pos _ _)
          have hmul := mul_le_mul_of_nonneg_left (half a χ F pos S L i b hb)
            (by positivity : 0 ≤ (S.card+1 : ℝ))
          rw [pow_succ]
          linarith only [hmul,hh,hpos]
      · exact (retain a χ F δ S L i b hb (lt_of_not_ge ht) hg).trans
          (recBound u (fun htail ↦ ho (.next (by omega) hb htail)))
  simpa only [Finset.card_empty,Nat.cast_zero,zero_add,one_mul] using
    aux l ∅ (by simp) 0 h hn


/-- Bounding the number of exceptional levels suffices, even if they depend
on the fixed test. -/
theorem count_levels {l h : ℕ} {δ : ℝ} (J : Finset ℕ)
    (good : ∀ S : Finset (Fin d), S.card < l → S.card ∉ J → ∀ L : Tri, Reach a S L →
      δ < H S L → ∃ i ∉ S, ∃ b, (S.card + 2 : ℝ) * gain a χ F S L i b ≤ H S L)
    (hj : J.card ≤ h) : ¬ Path a χ F l δ ∅ 0 (h+1) := by
  have aux {S : Finset (Fin d)} {L : Tri} {u : ℕ} (p : Path a χ F l δ S L u)
      (hr : Reach a S L) : u ≤ (J.filter (S.card ≤ ·)).card := by
    induction p with
    | stop => exact Nat.zero_le _
    | @next S L i b u hs hb _ ih =>
      have hh := ih (.next i hb.1 b hr)
      rw [Finset.card_insert_of_notMem hb.1] at hh
      exact hh.trans (Finset.card_le_card (Finset.monotone_filter_right _ (fun _ h ↦ by omega)))
    | @count S L i b u hs hb bad _ ih =>
      have hh := ih (.next i hb.1 b hr)
      rw [Finset.card_insert_of_notMem hb.1] at hh
      have hj' : S.card ∈ J := by
        by_contra hn
        obtain ⟨j,hj,b',hle⟩ := good S hs hn L hr bad.1
        exact (bad.2 j hj b').not_ge hle
      have he : J.filter (S.card ≤ ·) = insert S.card (J.filter (S.card+1 ≤ ·)) := by
        ext t
        simp only [Finset.mem_insert,Finset.mem_filter]
        by_cases heq : t = S.card
        · simp [heq,hj']
        · simp [heq,show S.card ≤ t ↔ S.card+1 ≤ t by omega]
      rw [he,Finset.card_insert_of_notMem (by simp)]
      exact Nat.succ_le_succ hh
  intro p
  have hle := (aux p .start).trans ((Finset.card_filter_le _ _).trans hj)
  omega

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
variable {r l : ℕ → ℕ} {P : Polynomial ℕ}

def Sparse (hr : ∀ k, r k ≤ dimension k) (l h : ℕ → ℕ) (A : ∀ k, ViewObserver k) (δ : ℕ → ℝ) : Prop :=
  ∀ k (E : LayoutAt r k)
        (t : Recycle.Coins ((r k).choose 2) (Security.count k)) (i : Fin (Security.count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (Security.count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k) (slots k (hr k))
            (0,v) t i z y x)^2
        ¬ Path (cutoff k) (narrow k) G (l k) (δ k) ∅ 0 (h k + 1)

local instance count_pos (k : ℕ) : NeZero (errorCount (native k) (dimension k) (publicSamples k)) :=
  ⟨by unfold errorCount publicSamples; omega⟩

theorem circular (lt : ∀ k, r k < dimension k)
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ r k)
    (hs : ∀ k, l k ≤ r k) (hl : Hard l)
    (h : ℕ → ℕ) (Q : Polynomial ℕ) (hq : ∀ k, 2^(h k) ≤ Q.eval k)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (A : ∀ k, ViewObserver k) (hd : Small A P)
    (he : Sparse (fun k ↦ (lt k).le) l h A δ) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) := by
  have hr := Suffix.raise hs (fun k ↦ (lt k).le) hl
  refine (TableGame.circular_iff lt A lo hd
    (IntervalCover.Circuit.hard_double.mpr
      (Dimension.raise_dimension (fun k ↦ (lt k).le) hr))).mpr ?_
  obtain ⟨ε,hε,hu⟩ := Suffix.late P (fun k ↦ (lt k).le) hl
  let β := fun k ↦ max (max (δ k) (ε k)) 0
  have hb : negligible (fun k ↦ ENNReal.ofReal (β k)) := by
    refine negligible_of_le ?_ (negligible_add hδ hε)
    intro k
    simp only [β,ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le,Pi.add_apply]
    exact max_le le_self_add le_add_self
  let R : Polynomial ℕ := Q * (2 * (Polynomial.X+1)^5 + 1)
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) (negligible_of_le ?_
    (negligible_polynomial_mul hb R))
  intro k
  let B := (2:ℝ)^h k * (l k + 1 : ℝ) * β k
  have hp : 0 ≤ β k := le_max_right _ _
  have hp' : 0 ≤ B := by unfold B; positivity
  have hgap : |remaining lt A k| ≤ Real.sqrt B := by
    apply Bridge.gap_le (narrow k) (cutoff k) (native k) (publicSamples k) (A k)
      (enough k (lt k).le) (wideRadius k) (retries k) (lt k) (Real.sqrt_nonneg _)
    intro E t i z y
    let G := fun v x ↦
      (response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k) (slots k (lt k).le)
        (0,v) t i z y x)^2
    have ht := path_bound (cutoff k) (narrow k) G (fun _ _ ↦ sq_nonneg _) (l k) (hs k)
      (δ k) (β k) hp ((le_max_left _ _).trans (le_max_left _ _))
      (fun S hS L ↦ (hu k (A k) (hd k) E t i z y S hS L).trans
        ((le_max_right _ _).trans (le_max_left _ _))) (h k) (he k E t i z y)
    have hz (s : Bits (r k)) : rest (q := modulus k) (cutoff k) ∅ s = Triangle.signal (cutoff k) s := by
      ext c
      simp [rest,part]
    simp only [Shared.Compose.energy,branchValue,hz,payload,Prod.fst_zero,Prod.snd_zero,
      vecMul_zero,sub_zero,add_zero] at ht
    simpa only [Nat.cast_one,one_mul] using! select_bound
      (Pair.instanceDraw (r k) (auxCount k) (narrow k))
      (fun (_ : Fin 1) x ↦ response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k)
        (slots k (lt k).le) (0,Triangle.signal (cutoff k) x.1) t i z y x)
      (fun _ ↦ 0) B (fun _ ↦ ht)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hgap 2
  rw [Real.sq_sqrt hp'] at hsq
  refine le_trans (ENNReal.ofReal_le_ofReal hsq) ?_
  have hj : R.eval k = Q.eval k * (dimension k + 1) := by
    simp [R,dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  rw [hj,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hp
  exact_mod_cast Nat.mul_le_mul (hq k) (Nat.add_le_add_right ((hs k).trans (lt k).le) 1)

/-- No estimate is needed at the first h stages, or when the energy is
already below δ. -/
def Middle (hr : ∀ k, r k ≤ dimension k) (l h : ℕ → ℕ) (A : ∀ k, ViewObserver k) (δ : ℕ → ℝ) : Prop :=
  ∀ k (E : LayoutAt r k)
        (t : Recycle.Coins ((r k).choose 2) (Security.count k)) (i : Fin (Security.count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (Security.count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k) (slots k (hr k))
            (0,v) t i z y x)^2
        ∀ S : Finset (Fin (r k)), h k ≤ S.card → S.card < l k → ∀ L : TableAt r k,
          Reach (cutoff k) S L → δ k < Shared.Compose.energy (cutoff k) (narrow k) G S L →
          ∃ j ∉ S, ∃ b, (S.card + 2 : ℝ) * gain (cutoff k) (narrow k) G S L j b ≤
            Shared.Compose.energy (cutoff k) (narrow k) G S L

theorem sparse_of_middle (hr : ∀ k, r k ≤ dimension k) (h : ℕ → ℕ)
    (A : ∀ k, ViewObserver k) (δ : ℕ → ℝ) (hm : Middle hr l h A δ) :
    Sparse hr l h A δ := by
  intro k E t i z y G
  apply count_levels _ _ G (Finset.range (h k)) _ (by simp)
  intro S hs hj L
  exact hm k E t i z y S (le_of_not_gt (fun hlt ↦ hj (Finset.mem_range.mpr hlt))) hs L

open Shared.Suffix

theorem cubic_middle (hl : Hard Reorder.Block.cubic)
    (h : ℕ → ℕ) (Q : Polynomial ℕ) (hq : ∀ k, 2^(h k) ≤ Q.eval k)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (A : ∀ k, ViewObserver k) (hd : Small A P)
    (hm : Middle (fun k ↦ (Suffix.fits k).le) Reorder.Block.cubic h A δ) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) := by
  have hs (k : ℕ) : Reorder.Block.cubic k ≤ blockSize k := by
    have := cubic_lt k
    unfold blockSize
    omega
  refine circular Suffix.fits ?_ hs hl h Q hq δ hδ A hd (sparse_of_middle _ h A δ hm)
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  refine le_trans ?_ (hs k)
  rw [Core.width_eq k (by omega)]
  unfold Reorder.Block.cubic scale
  nlinarith [Nat.mul_le_mul_left ((k+1)^2) (show 3 ≤ k+1 by omega)]

def skip (k : ℕ) := Nat.log 2 (k+1) + 1

theorem cubic_log (hl : Hard Reorder.Block.cubic)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (A : ∀ k, ViewObserver k) (hd : Small A P)
    (hm : Middle (fun k ↦ (Suffix.fits k).le) Reorder.Block.cubic skip A δ) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) := by
  refine cubic_middle hl skip ((Polynomial.X + 1) * 2) ?_ δ hδ A hd hm
  intro k
  rw [skip,pow_succ,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by omega))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Relative
