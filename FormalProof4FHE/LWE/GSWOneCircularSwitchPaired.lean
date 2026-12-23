import FormalProof4FHE.LWE.GSWOneCircularSwitchLayers
import FormalProof4FHE.LWE.GSWOneCircularShuffleRestrict
import FormalProof4FHE.LWE.GSWOneCircularInternalMatching
import FormalProof4FHE.LWE.GSWOneCircularInternalFamily
import FormalProof4FHE.LWE.GSWOneCircularSubset

/-! # Two families of parity checks force a matching on the stored-key spectrum -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Layers.Paired
open Restriction Prediction Extrapolate Interaction

variable {n d m r : ℕ} (C B : Fin m → Check n d) (f : Flags n → ℝ)

noncomputable def table (S T : Groups m) := mass B (project C f S) T

theorem commute (S T : Groups m) :
    table C B f S T = table B C f T S := by
  unfold table mass project
  exact Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

theorem contract {b : ℝ} (h : ∀ a, |transform f a| ≤ b)
    (S : Groups m) (a : Flags n) : |transform (project C f S) a| ≤ b := by
  induction S using Finset.induction_on generalizing a with
  | empty => rw [empty]; exact h _
  | @insert i S _ ih =>
    rw [Layers.update]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_)
    have ht : |(Parity.walsh (C i).target t : ℝ)| = 1 := by
      rcases Parity.unit (C i).target t with ht|ht <;> simp [ht]
    rw [abs_mul,ht,one_mul]
    exact ih _

theorem entry {b : ℝ} (h : ∀ (c : Check n d) (a : Flags n),
    (𝔼 t, |transform f (Parity.combine a (cut c t))|) ≤ b)
    (S T : Groups m) (hs : S.Nonempty) : |table C B f S T| ≤ b := by
  have hx := contract B (project C f S) (joint C f (fun i ↦ h (C i)) S hs)
    T Parity.emptyBits
  simpa [table,mass,transform,Parity.walsh,Parity.emptyBits,Parity.bitSign] using hx

noncomputable def surviving (r : ℕ) :=
  ∑ z ∈ Finset.univ.filter (fun z ↦ r ≤ (misses C z).card ∧ r ≤ (misses B z).card),
    f z * GridRecursion.prob r m (misses B z).card * GridRecursion.prob r m (misses C z).card

theorem formula (hm : r^2 ≤ m) :
    Sides.residual 1 r (table C B f) = surviving C B f r := by
  have hn : 1*r^2 ≤ m := by simpa using hm
  rw [Sides.general_survivors 1 r (table C B f) f (misses C) (misses B) (fun _ _ ↦ rfl) hn]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Sides.kernel_eq 1 r hn,Sides.kernel_eq 1 r hn]
  change _ = f z * ((-1:ℝ)^r * Sides.kernel 1 r m (misses B z).card) *
    ((-1:ℝ)^r * Sides.kernel 1 r m (misses C z).card)
  have he : (-1:ℝ)^r * (-1:ℝ)^r = 1 := by rw [← mul_pow]; simp
  linear_combination -f z * Sides.kernel 1 r m (misses B z).card *
    Sides.kernel 1 r m (misses C z).card * he

theorem punctured (G : Groups m → Groups m → ℝ) (r : ℕ) :
    Sides.residual 1 r (fun S T ↦ G S T - if S = ∅ ∧ T = ∅ then G ∅ ∅ else 0) =
      Sides.residual 1 r G - G ∅ ∅ := by
  have h (j : ℕ) : node 1 r j = 0 ↔ j = r := by
    simp [node]
    omega
  have he (j : ℕ) (g : Groups m → ℝ) (x : ℝ) :
      Interaction.mean (fun S ↦ g S - if S = ∅ then x else 0) (node 1 r j) =
        Interaction.mean g (node 1 r j) - if j = r then x else 0 := by
    rw [Interaction.mean,Interaction.mean,Finset.sum_sub_distrib,sub_div]
    by_cases hj : j = r
    · simp [hj,node_center,layer]
    · simp [layer,hj,Ne.symm (mt (h j).mp hj)]
  have hl (i j : ℕ) : Sides.layers 1 r
      (fun S T ↦ G S T - if S = ∅ ∧ T = ∅ then G ∅ ∅ else 0) i j =
      Sides.layers 1 r G i j - if i = r ∧ j = r then G ∅ ∅ else 0 := by
    have hx (S : Groups m) : Interaction.mean
        (fun T ↦ G S T - if S = ∅ ∧ T = ∅ then G ∅ ∅ else 0) (node 1 r j) =
        Interaction.mean (G S) (node 1 r j) -
          if S = ∅ then (if j = r then G ∅ ∅ else 0) else 0 := by
      by_cases hs : S = ∅
      · simpa [hs] using he j (G S) (G ∅ ∅)
      · simp [hs]
    simp only [Sides.layers,hx,he]
    rw [ite_and]
  simp only [Sides.residual,funext (hl _),Sides.line_sub,Sides.hole]

theorem error (hr : 0 < r) (hm : r^2 ≤ m) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (c : Check n d) (a : Flags n), (𝔼 t, |transform f (Parity.combine a (cut c t))|) ≤ b) :
    |(∑ z, f z) - surviving C B f r| ≤ ((2*r+1 : ℕ) : ℝ)^2 * b := by
  have he := Internal.Shuffle.grid_bound (fun S T ↦ table C B f S T -
      if S = ∅ ∧ T = ∅ then table C B f ∅ ∅ else 0) r hr b hb (by
    intro S T
    split
    · next hst => simpa [hst.1,hst.2] using hb
    next hst =>
      rw [sub_zero]
      rcases S.eq_empty_or_nonempty with hs|hs
      · rw [commute]
        exact entry B C f h T S (Finset.nonempty_iff_ne_empty.mpr fun ht ↦ hst ⟨hs,ht⟩)
      · exact entry C B f h S T hs)
  rw [punctured,formula C B f hm,abs_sub_comm] at he
  simpa only [table,mass,empty] using he

def checks (P : Internal.Blocks n m d) (i : Fin m) : Check n d :=
  internalCheck (Interaction.layout (P.size i))

def edgesOf (z : Flags n) : Groups (n.choose 2) := Finset.univ.filter fun u ↦ z u = true

theorem in_part {S : Groups n} (h : d ≤ S.card) (x : Fin n)
    (hx : block (Interaction.layout h) x = true) : x ∈ S := by
  obtain ⟨v,rfl⟩ := (Interaction.layout h).surjective x
  cases v with
  | inl i =>
    exact inside_sub h (((Interaction.inside h).orderIsoOfFin (inside_card h)) i).property
  | inr i => simp [block] at hx

theorem subset (P : Internal.Blocks n m d) (z : Flags n) :
    misses (checks P) z ⊆ Internal.touches P (edgesOf z) := by
  intro i hi
  obtain ⟨_,hn⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  by_contra h
  apply hn
  intro t
  have ht : Parity.walsh (checks P i).target t = 1 := by
    simp [checks,internalCheck,Parity.walsh,Parity.emptyBits,Parity.bitSign]
  rw [ht,Parity.walsh]
  refine Finset.prod_eq_one fun u _ ↦ ?_
  by_cases hu : z u = true
  · have he : (checks P i).edges u = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp
        (show block (Interaction.layout (P.size i)) (Half.pair u).1 &&
          block (Interaction.layout (P.size i)) (Half.pair u).2 = true from he)
      exact h ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,
        in_part _ _ ha,in_part _ _ hb⟩
    simp [cut,select,he,Parity.emptyBits,Parity.bitSign]
  · simp [Bool.eq_false_iff.mpr hu,Parity.bitSign]

theorem matching (e : (Fin 2 × Fin m) × Fin d ≃ Fin n) (z : Flags n)
    (h : r ≤ (misses (checks (Internal.side e 0)) z).card ∧
      r ≤ (misses (checks (Internal.side e 1)) z).card) :
    Internal.hasMatching r (edgesOf z) :=
  Internal.forces_matching e r _ ⟨h.1.trans (Finset.card_le_card (subset _ _)),
    h.2.trans (Finset.card_le_card (subset _ _))⟩

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev PartitionAt (k : ℕ) :=
  (Fin 2 × Fin ((k+1)^2)) × Fin (cubic k) ≃ Fin (dimension k)

def family {k : ℕ} (e : PartitionAt k) (u : Fin 2) : Fin ((k+1)^2) → Check (dimension k) (cubic k) :=
  checks (Internal.side e u)

noncomputable def remaining {k : ℕ} (e : PartitionAt k) (D : ViewObserver k) :=
  surviving (family e 0) (family e 1) (coefficient (edgeGap k D)) (k+1)

open scoped Classical in
theorem matching_only {k : ℕ} (e : PartitionAt k) (D : ViewObserver k) :
    remaining e D =
      surviving (family e 0) (family e 1) (fun z ↦
        if Internal.hasMatching (k+1) (edgesOf z) then coefficient (edgeGap k D) z else 0) (k+1) := by
  unfold remaining surviving
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [ite_eq_left (matching e z (Finset.mem_filter.mp hz).2)]

theorem origin_value (k : ℕ) (D : ViewObserver k) :
    ∑ z, coefficient (edgeGap k D) z = edgeGap k D Parity.emptyBits := by
  simpa [Parity.walsh,Parity.bitSign,Parity.emptyBits] using inversion (edgeGap k D) Parity.emptyBits

theorem uniform {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (e : PartitionAt k), |edgeGap k (D k) Parity.emptyBits - remaining e (D k)| ≤ ε k := by
  obtain ⟨b,hb,h⟩ := Partial.uniform P hl
  refine ⟨fun k ↦ ((2*(k+1)+1 : ℕ) : ℝ)^2 * b k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul hb ((2*(Polynomial.X+1)+1)^2))
    intro k
    rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_pow]
  intro k e
  have hb0 : 0 ≤ b k := by
    let c := family e 0 ⟨0,by positivity⟩
    exact (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
      (h k _ (hd k) c.layout Parity.emptyBits _ c.complete)
  have hx := error (family e 0) (family e 1) (coefficient (edgeGap k (D k)))
    (Nat.succ_pos k) le_rfl hb0 (by
      intro c a
      simp only [shifted]
      exact h k _ (hd k) c.layout a _ c.complete)
  rw [origin_value] at hx
  exact hx

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (e : ∀ k, PartitionAt k := Internal.partition) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (remaining (e k) (D k))|) := by
  obtain ⟨ε,hε,h⟩ := uniform hl D hd
  refine negligible_of_le ?_ hε
  intro k
  rw [← origin_sum,origin_value]
  exact ENNReal.ofReal_le_ofReal ((abs_abs_sub_abs_le _ _).trans (h k (e k)))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Layers.Paired
