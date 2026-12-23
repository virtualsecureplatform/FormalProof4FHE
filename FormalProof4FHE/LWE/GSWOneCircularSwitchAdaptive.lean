import FormalProof4FHE.LWE.GSWOneCircularSwitchCube

/-! # Selecting hidden LWE blocks using the full secret

Each option has its own layout and affine translation. The proof can use a
secret-dependent option at the cost of its maximum weight on each fiber,
averaged over exterior assignments. The binary LWE circuit only needs one
fixed layout, exterior assignment and translation at a time.
-/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction

variable {q n d m : ℕ} [NeZero q]
local notation "LayoutE" => Fin d ⊕ Fin (n-d) ≃ Fin n

structure Choice (n d m : ℕ) where
  block : Fin m → Fin d ⊕ Fin (n-d) ≃ Fin n
  weight : Fin m → Bits n → ℝ
  cap : Fin m → Bits (n-d) → ℝ
  positive : ∀ i r, 0 ≤ weight i r
  dominated : ∀ i s b, weight i (join (block i) Bool (s,b)) ≤ cap i b

variable (A : Choice n d m)

noncomputable def cost := ∑ i, 𝔼 b, A.cap i b

def outside (i : Fin m) (r : Bits n) := ((join (A.block i) Bool).symm r).2

theorem exterior_mean (e : LayoutE) (f : Bits n → ℝ) :
    (𝔼 r, f r) = 𝔼 b, 𝔼 s, f (join e Bool (s,b)) := by
  rw [← Fintype.expect_equiv (join e Bool) (fun x ↦ f (join e Bool x)) f (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]

theorem cost_eq : cost A = 𝔼 r, ∑ i, A.cap i (outside A i r) := by
  rw [cost,Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [exterior_mean (A.block i)]
  simp [outside]

theorem partition (h : ∀ r, ∑ i, A.cap i (outside A i r) = 1) : cost A = 1 := by
  simp [cost_eq,h]

theorem weighted (F : Fin m → Bits n → ℝ) {ε : ℝ}
    (h : ∀ i b, (𝔼 s, |F i (join (A.block i) Bool (s,b))|) ≤ ε) :
    (𝔼 r, ∑ i, A.weight i r * |F i r|) ≤ cost A * ε := by
  rw [Finset.expect_sum_comm,cost,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [exterior_mean (A.block i),Finset.expect_mul]
  refine Finset.expect_le_expect fun b _ ↦ ?_
  have hp := (A.positive i _).trans (A.dominated i (fun _ ↦ false) b)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i b) hp)
  rw [Finset.mul_expect]
  exact Finset.expect_le_expect fun s _ ↦
    mul_le_mul_of_nonneg_right (A.dominated i s b) (abs_nonneg _)

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
variable (T : Fin m → Bits (n-d) → BatchTranscript (ZMod q) d (errorCount g n p))

noncomputable def trial (i : Fin m) (r : Bits n) : ℝ :=
  response g p χ D r (phase g p (T i (outside A i r)) (((join (A.block i) Bool).symm r).1) -
    Restriction.internal (A.block i) g p (((join (A.block i) Bool).symm r).1))

noncomputable def total (r : Bits n) := ∑ i, A.weight i r * |trial A g p χ D T i r|

theorem bound {ε : ℝ} (hc : ∀ e : LayoutE, Controlled g p e χ D ε) :
    (𝔼 r, total A g p χ D T r) ≤ cost A * ε := by
  apply weighted A (trial A g p χ D T)
  intro i b
  simp only [trial,outside,Equiv.symm_apply_apply]
  exact exterior_bound g p χ D _ (hc _) b _

open scoped Classical in
noncomputable def remainder (r : Bits n) :=
  let z := response g p χ D r 0
  if total A g p χ D T r < |z| then z else 0

theorem reduction {ε : ℝ} (hc : ∀ e : LayoutE, Controlled g p e χ D ε) :
    |advantage g n p χ D - (|𝔼 r, remainder A g p χ D T r|)| ≤ cost A * ε := by
  rw [genuine_gap]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect fun r _ ↦ ?_).trans
    (bound A g p χ D T hc))
  simp only [remainder]
  split
  · rw [sub_self,abs_zero]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (A.positive i r) (abs_nonneg _)
  next h => simpa using le_of_not_gt h

variable (L : Fin m → (Fin d ⊕ Fin (n-d) ≃ Fin n)) (select : Bits n → Fin m)

open scoped Classical in
noncomputable def chosen : Choice n d m where
  block := L
  weight i r := if select r = i then 1 else 0
  cap i b := if ∃ s, select (join (L i) Bool (s,b)) = i then 1 else 0
  positive := by intros; split <;> norm_num
  dominated := by
    intro i s b
    split
    next h => simp [show ∃ t, select (join (L i) Bool (t,b)) = i from ⟨s,h⟩]
    split <;> norm_num

theorem selected_total (r : Bits n) :
    total (chosen L select) g p χ D T r =
      |trial (chosen L select) g p χ D T (select r) r| := by
  unfold total
  rw [Finset.sum_eq_single (select r)]
  · simp [chosen]
  · intro i _ hi
    simp [chosen,Ne.symm hi]
  simp

theorem no_loss (h : ∀ i b s t, select (join (L i) Bool (s,b)) = i →
    select (join (L i) Bool (t,b)) = i) : cost (chosen L select) = 1 := by
  classical
  apply partition
  intro r
  have he (i : Fin m) :
      (∃ s, select (join (L i) Bool (s,outside (chosen L select) i r)) = i) ↔ select r = i := by
    let t := ((join (L i) Bool).symm r).1
    have hr : join (L i) Bool (t,outside (chosen L select) i r) = r := by
      simp [t,outside,chosen]
    constructor
    · rintro ⟨s,hs⟩
      have ht := h i _ s t hs
      rwa [hr] at ht
    · intro hs
      exact ⟨t,by rwa [hr]⟩
  have hu (i : Fin m) : (chosen L select).cap i (outside (chosen L select) i r) =
      if select r = i then 1 else 0 := by
    simp only [chosen] at he ⊢
    simp only [he]
  simp [hu]

theorem selected_erasure {ε : ℝ} (hc : ∀ e : LayoutE, Controlled g p e χ D ε)
    (U : Fin m → Bits (n-d) → Groups (errorCount g n p))
    (hu : ∀ i b, covers g p (L i) (U i b)) :
    (𝔼 r, |response g p χ D r (erase g p r
      (U (select r) (outside (chosen L select) (select r) r)))|) ≤ cost (chosen L select) * ε := by
  let V := fun i b ↦ mask g p (U i b) (correction g p (L i) b)
  refine le_trans (Finset.expect_le_expect fun r _ ↦ ?_)
    (bound (chosen L select) g p χ D V hc)
  rw [selected_total]
  have h (i : Fin m) : trial (chosen L select) g p χ D V i r =
      response g p χ D r (erase g p r (U i (outside (chosen L select) i r))) := by
    let x := (join (L i) Bool).symm r
    have hx := erase_phase g p (L i) (U i x.2) (hu i _) x.1 x.2
    rw [Prod.mk.eta,Equiv.apply_symm_apply] at hx
    exact congrArg (response g p χ D r) hx.symm
  rw [h]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r a : ℕ → ℕ} {P : Polynomial ℕ}
  (D : ∀ k, ViewObserver k)
  (C : ∀ k, Choice (dimension k) (r k) (a k))
  (V : ∀ k, Fin (a k) → Bits (dimension k - r k) →
    BatchTranscript (ZMod (modulus k)) (r k) (count k))

noncomputable def target (k : ℕ) :=
  |𝔼 s, remainder (C k) (native k) (publicSamples k) (fresh k) (D k) (V k) s|

theorem approximation (hl : Hard r) (hd : Small D P)
    (N : Polynomial ℕ) (hN : ∀ k, cost (C k) ≤ N.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) - target D C V k|) := by
  obtain ⟨ε,hε,hc⟩ := uniform_menu P 1 hl
  have hn : negligible (fun k ↦ ENNReal.ofReal (max (ε k) 0)) := by
    simpa [ENNReal.ofReal_max] using hε
  refine negligible_of_le ?_ (negligible_polynomial_mul hn N)
  intro k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he : 0 ≤ max (ε k) 0 := le_max_right _ _
  refine le_trans (reduction (C k) _ _ _ _ (V k) (ε := max (ε k) 0) ?_)
    (mul_le_mul_of_nonneg_right (hN k) he)
  intro u b t
  exact (hc k _ (hd k) u (fun _ ↦ b) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)).trans (le_max_left _ _)

theorem circular_iff (hl : Hard r) (hd : Small D P)
    (N : Polynomial ℕ) (hN : ∀ k, cost (C k) ≤ N.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target D C V k)) := by
  have h := approximation D C V hl hd N hN
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((le_abs_self _).trans (abs_sub_comm _ _).le))
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive
