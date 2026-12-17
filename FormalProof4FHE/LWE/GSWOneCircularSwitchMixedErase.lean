import FormalProof4FHE.LWE.GSWOneCircularSwitchMixed

/-! # Erasing a quadratic block at arbitrary offsets of the signal key -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase
open Restriction Prediction Interaction GSWSelfKey GSWSampling

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Half" => BatchTranscript (ZMod q) d M

def reflect (x : Bits d) (t : Half) : Half :=
  (Matrix.of (fun i j ↦ if x i then -t.1 i j else t.1 i j),
    t.2 - vecMul (binaryEmbed x) t.1)

omit [NeZero q] in
theorem reflect_phase (x s : Bits d) (t : Half) :
    phase g p (reflect g p x t) s = phase g p t (Parity.combine s x) := by
  unfold phase reflect
  simp only [sub_sub]
  apply congrArg (fun z ↦ t.2 - z)
  funext j
  simp only [Pi.add_apply,vecMul,dotProduct,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hx : x i <;> cases hs : s i <;> simp [binaryEmbed,Parity.combine,hx,hs]

variable (e : Fin d ⊕ Fin (n-d) ≃ Fin n)

def patch (U : Groups M) (x : Bits d) (b c : Bits (n-d)) : Half :=
  correction g p e b + reflect g p x
    (Cube.mask g p U (correction g p e c) - correction g p e c)

def offset (U : Groups M) (r t : Bits n) :=
  erase g p t U - reset g p t + reset g p r

theorem patched (U : Groups M) (hu : covers g p e U)
    (s x : Bits d) (b c : Bits (n-d)) :
    offset g p U (join e Bool (s,b)) (join e Bool (Parity.combine s x,c)) =
      phase g p (patch g p e U x b c) s - Restriction.internal e g p s := by
  have hadd (v w : Half) (y : Bits d) :
      phase g p (v+w) y = phase g p v y + phase g p w y := by
    simp only [phase,Prod.fst_add,Prod.snd_add,vecMul_add]
    abel
  have hsub (v w : Half) (y : Bits d) :
      phase g p (v-w) y = phase g p v y - phase g p w y := by
    rw [eq_sub_iff_add_eq,← hadd,sub_add_cancel]
  rw [offset,patch,hadd,reflect_phase,hsub,erase_phase g p e U hu,
    ← zero_phase,← zero_phase]
  abel

variable (χ : ProbComp (ZMod q)) (D : Observer g n p)

noncomputable def withoutBlock (U : Groups M) (r t : Bits n) :=
  response g p χ D r (offset g p U r t)

theorem arbitrary {ε : ℝ} (hc : Controlled g p e χ D ε)
    (U : Groups M) (hu : covers g p e U) (x : Bits n) :
    (𝔼 r, |withoutBlock g p χ D U r (Parity.combine r x)|) ≤ ε := by
  let F := fun r ↦ |withoutBlock g p χ D U r (Parity.combine r x)|
  change (𝔼 r, F r) ≤ ε
  rw [← Fintype.expect_equiv (join e Bool) (fun z ↦ F (join e Bool z)) F (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  let u := (join e Bool).symm x
  have he (s : Bits d) : Parity.combine (join e Bool (s,b)) x =
      join e Bool (Parity.combine s u.1,Parity.combine b u.2) := by
    funext i
    obtain ⟨z,rfl⟩ := e.surjective i
    cases z <;> simp [u,join,Parity.combine]
  simp only [F,withoutBlock,he,patched g p e U hu]
  exact exterior_bound g p χ D e hc b _

theorem small_change {ε : ℝ} (hc : Controlled g p e χ D ε)
    (U : Groups M) (hu : covers g p e U) (S : Groups n) (i : Fin n) :
    |change (withoutBlock g p χ D U) S i| ≤ 4 * ε := by
  have h (x : Bits n) : |diagonal (withoutBlock g p χ D U) x| ≤ ε :=
    (Finset.abs_expect_le _ _).trans (arbitrary g p e χ D hc U hu x)
  unfold change
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  rw [flip,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := abs_sub _ _ |>.trans (add_le_add (h (Ball.mask S x))
    (h (Prediction.toggle i (Ball.mask S x))))
  linarith

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ} {P : Polynomial ℕ} (A : ∀ k, ViewObserver k)

abbrev Columns (k : ℕ) := Groups (errorCount (native k) (dimension k) (publicSamples k))

def qualifies (r : ℕ → ℕ) (k : ℕ) (U : Columns k) : Prop :=
  ∃ e : LayoutAt r k, covers (native k) (publicSamples k) e U

/-- The change in the mixed statistic on restoring exactly U. -/
noncomputable def restored (k : ℕ) (U : Columns k) (S : Groups (dimension k))
    (i : Fin (dimension k)) :=
  change (accept A k) S i -
    change (withoutBlock (native k) (publicSamples k) (fresh k) (A k) U) S i

theorem uniform (hl : Hard r) (hd : Small A P) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k U, qualifies r k U → ∀ S i,
        |change (accept A k) S i - restored A k U S i| ≤ 4 * b k := by
  obtain ⟨b,hb,h⟩ := uniform_menu P 1 hl
  refine ⟨b,hb,?_⟩
  rintro k U ⟨e,he⟩ S i
  rw [restored,sub_sub_cancel]
  refine small_change _ _ e _ _ ?_ U he S i
  intro a u
  exact h k _ (hd k) e (fun _ ↦ a) (fun _ ↦ u) (fun _ ↦ ⟨0,by simp⟩)

theorem secure (hl : Hard r) (hd : Small A P) (hr : ∀ k, r k ≤ dimension k)
    {a : ℕ → ℝ} (ha : negligible (fun k ↦ ENNReal.ofReal (a k)))
    (hc : ∀ᶠ k in Filter.atTop, ∀ S : Groups (dimension k), S.card < r k →
      (∃ i ∉ S, ∃ U, qualifies r k U ∧ restored A k U S i ≤ 4 * a k) ∧
      (∃ j ∉ S, ∃ V, qualifies r k V ∧ -(4 * a k) ≤ restored A k V S j)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) := by
  obtain ⟨b,hb,h⟩ := uniform A hl hd
  refine Mixed.secure A hl hd hr (negligible_ofReal_add ha hb) ?_
  filter_upwards [hc] with k hk
  intro S hs
  obtain ⟨⟨i,hi,U,hu,hi'⟩,⟨j,hj,V,hv,hj'⟩⟩ := hk S hs
  refine ⟨⟨i,hi,?_⟩,⟨j,hj,?_⟩⟩
  · linarith [(abs_le.mp (h k U hu S i)).2]
  linarith [(abs_le.mp (h k V hv S j)).1]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase
