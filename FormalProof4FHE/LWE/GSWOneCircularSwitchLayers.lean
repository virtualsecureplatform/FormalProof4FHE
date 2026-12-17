import FormalProof4FHE.LWE.GSWOneCircularSwitchGraph
import FormalProof4FHE.LWE.GSWOneCircularGridRecursion
import FormalProof4FHE.LWE.GSWOneCircularGridUnit

/-! # Simultaneous parity checks by averaging over subsets of blocks -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Layers
open Restriction Prediction Extrapolate Interaction

variable {n d m r : ℕ} (C : Fin m → Check n d) (f : Flags n → ℝ)

def misses (z : Flags n) : Groups m := Finset.univ.filter fun i ↦ ¬ agreesWith (C i) z

noncomputable def project (S : Groups m) (z : Flags n) :=
  f z * Sides.avoid (misses C z) S

theorem empty : project C f ∅ = f := by
  funext z
  simp [project,Sides.avoid,monomialAt]

theorem insert (S : Groups m) (i : Fin m) (z : Flags n) :
    project C f (Insert.insert i S) z =
      project C f S z - discard (C i) (project C f S) z := by
  have he : misses C z ⊆ (Insert.insert i S)ᶜ ↔ agreesWith (C i) z ∧ misses C z ⊆ Sᶜ := by
    constructor
    · intro h
      constructor
      · by_contra hn
        exact Finset.mem_compl.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hn⟩))
          (Finset.mem_insert_self _ _)
      · exact fun j hj ↦ Finset.mem_compl.mpr fun hv ↦
          Finset.mem_compl.mp (h hj) (Finset.mem_insert_of_mem hv)
    · rintro ⟨hi,hs⟩ j hj
      apply Finset.mem_compl.mpr
      intro h
      rcases Finset.mem_insert.mp h with h|h
      · subst j
        exact (Finset.mem_filter.mp hj).2 hi
      · exact Finset.mem_compl.mp (hs hj) h
  simp only [project,Sides.avoid,monomialAt,discard,he]
  by_cases h : agreesWith (C i) z <;> simp [h]

theorem update (S : Groups m) (i : Fin m) (a : Flags n) :
    transform (project C f (Insert.insert i S)) a =
      𝔼 t, (Parity.walsh (C i).target t : ℝ) *
        transform (project C f S) (Parity.combine a (cut (C i) t)) := by
  rw [← removal]
  simp only [transform,insert,mul_sub,Finset.sum_sub_distrib]

theorem joint {b : ℝ} (h : ∀ i (a : Flags n),
    (𝔼 t, |transform f (Parity.combine a (cut (C i) t))|) ≤ b)
    (S : Groups m) (hs : S.Nonempty) (a : Flags n) :
    |transform (project C f S) a| ≤ b := by
  induction S using Finset.induction_on generalizing a with
  | empty => simp at hs
  | @insert i S _ ih =>
    rw [update]
    refine (Finset.abs_expect_le _ _).trans ?_
    have ht (t : Bits d) : |(Parity.walsh (C i).target t : ℝ)| = 1 := by
      rcases Parity.unit (C i).target t with ht|ht <;> simp [ht]
    simp only [abs_mul,ht,one_mul]
    rcases S.eq_empty_or_nonempty with hS|hS
    · rw [hS,empty]
      exact h i a
    · exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ih hS _

noncomputable def mass (S : Groups m) := ∑ z, project C f S z

theorem level {b : ℝ} (h : ∀ i (a : Flags n),
    (𝔼 t, |transform f (Parity.combine a (cut (C i) t))|) ≤ b)
    (j : ℕ) (hj : 1 ≤ j) (hm : j ≤ m) :
    |Interaction.mean (mass C f) j| ≤ b := by
  have hp : 0 < (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hm
  rw [Interaction.mean,abs_div,Nat.abs_cast,div_le_iff₀ hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ layer m j, b) (Finset.sum_le_sum fun S hs ↦ ?_) ?_
  · have hS := (Finset.mem_powersetCard.mp hs).2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    simpa [transform,mass,Parity.walsh,Parity.emptyBits,Parity.bitSign] using
      joint C f h S hne Parity.emptyBits
  · rw [Finset.sum_const,nsmul_eq_mul,Interaction.count,mul_comm]

noncomputable def tail (r : ℕ) :=
  ∑ z ∈ Finset.univ.filter (fun z ↦ r ≤ (misses C z).card),
    f z * GridRecursion.prob r m (misses C z).card

theorem expansion (hm : r^2 ≤ m) :
    GridRecursion.average r (Interaction.mean (mass C f)) = tail C f r := by
  have he (j : ℕ) : Interaction.mean (mass C f) j =
      ∑ z, f z * Interaction.mean (Sides.avoid (misses C z)) j :=
    Sides.mean_weighted f (fun z ↦ Sides.avoid (misses C z)) j
  have hx : Extrapolate.difference 1 r (Interaction.mean (mass C f)) =
      ∑ z, f z * Sides.multiplier 1 r (misses C z) := by
    change Sides.line r (fun i ↦ Interaction.mean (mass C f) (node 1 r i)) = _
    simp only [he]
    exact Sides.line_weighted r f (fun z i ↦ Interaction.mean (Sides.avoid (misses C z)) (node 1 r i))
  rw [GridRecursion.average,hx,Finset.mul_sum,tail,Finset.sum_filter]
  have hn : 1*r^2 ≤ m := by simpa using hm
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split
  · rw [Sides.kernel_eq 1 r hn,mul_left_comm]
    rfl
  · rw [Sides.multiplier_zero 1 r hn _ (lt_of_not_ge ‹_›),mul_zero,mul_zero]

theorem weight_interval (hm : r^2 ≤ m) (z : Flags n) :
    GridRecursion.prob r m (misses C z).card ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨GridRecursion.nonneg _ _ _ hm (by simpa using Finset.card_le_univ (misses C z)),?_⟩
  refine (le_abs_self _).trans ?_
  rw [GridRecursion.prob,GridRecursion.average,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact Sides.kernel_unit _ _ _ _

theorem bound (hr : 0 < r) (hm : r^2 ≤ m) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i (a : Flags n), (𝔼 t, |transform f (Parity.combine a (cut (C i) t))|) ≤ b) :
    |(∑ z, f z) - tail C f r| ≤ ((2*r+1 : ℕ) : ℝ) * b := by
  let F := Interaction.mean (mass C f)
  have h0 : F 0 = ∑ z, f z := by
    simp [F,Interaction.mean,layer,mass,empty]
  let G := fun j ↦ F j - if j = 0 then F 0 else 0
  have he : Extrapolate.difference 1 r G =
      Extrapolate.difference 1 r F - (-1:ℝ)^r * F 0 := by
    change Sides.line r (fun i ↦ F (node 1 r i) - if node 1 r i = 0 then F 0 else 0) = _
    rw [Sides.line_sub,← Sides.center]
    congr 1
    apply Sides.line_congr
    intro i hi
    by_cases hu : i = r
    · simp [hu,node_center]
    · simp [hu,show node 1 r i ≠ 0 from Nat.ne_of_gt (node_range hi hu).1]
  have hh := Extrapolate.approximation 1 r G 0 (by simpa using hr) b (by
    intro i hi
    rw [Polynomial.eval_zero,sub_zero]
    by_cases hu : i = r
    · simpa [G,hu,node_center] using hb
    obtain ⟨hj,hj'⟩ := node_range (d := 1) hi hu
    simp only [G,ite_eq_right (Nat.ne_of_gt hj),sub_zero]
    exact level C f h _ hj (hj'.trans (by simpa using hm)))
  have hs : (-1:ℝ)^r * Extrapolate.difference 1 r G = tail C f r - ∑ z, f z := by
    rw [he,mul_sub,← mul_assoc,← mul_pow,← expansion C f hm,GridRecursion.average,h0]
    simp [F]
  rw [abs_sub_comm,← hs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact hh

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem origin_sum (k : ℕ) (D : ViewObserver k) :
    |∑ z, coefficient (edgeGap k D) z| =
      advantage (native k) (dimension k) (publicSamples k) (fresh k) D := by
  have h : ∑ z, coefficient (edgeGap k D) z = edgeGap k D Parity.emptyBits := by
    simpa [Parity.walsh,Parity.bitSign,Parity.emptyBits] using
      inversion (edgeGap k D) Parity.emptyBits
  rw [h]
  unfold edgeGap Parity.emptyBits
  rw [show publicMap (native k) (publicSamples k) (whole (dimension k)) (fun _ ↦ false) = id
    from funext (Switch.identity _ _ _),Function.comp_id]
  rfl

theorem approximation {w M : ℕ → ℕ} {P : Polynomial ℕ} (hl : Hard w)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (checks : ∀ k, Fin (M k) → Check (dimension k) (w k))
    (R : Polynomial ℕ) (hr : ∀ k, 0 < R.eval k) (hm : ∀ k, (R.eval k)^2 ≤ M k) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (tail (checks k) (coefficient (edgeGap k (D k))) (R.eval k))|) := by
  obtain ⟨b,hb,h⟩ := Partial.uniform P hl
  refine negligible_of_le ?_ (negligible_polynomial_mul hb (2*R+1))
  intro k
  have hb0 : 0 ≤ b k := by
    let i : Fin (M k) := ⟨0,(pow_pos (hr k) 2).trans_le (hm k)⟩
    exact (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
      (h k _ (hd k) (checks k i).layout Parity.emptyBits _ (checks k i).complete)
  have hx := bound (checks k) (coefficient (edgeGap k (D k))) (hr k) (hm k) hb0 (by
    intro i a
    simp only [shifted]
    exact h k _ (hd k) (checks k i).layout a _ (checks k i).complete)
  rw [← origin_sum,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_one,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((abs_abs_sub_abs_le _ _).trans hx)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Layers
