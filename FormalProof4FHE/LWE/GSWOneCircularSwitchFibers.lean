import FormalProof4FHE.LWE.GSWOneCircularSwitchNeedle

/-! # Deterministic secret-dependent corrections on nontrivial fibers -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Labels.Needle.Fibers
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction
open Separate Separate.Cube Separate.Cube.Adaptive.Threshold
open GSWStoredSecurityView GSWQuadraticPreimageGSW

variable {n d w q : ℕ} [NeZero q] (e : Fin d × Fin w ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "BlockE" => Fin d ⊕ Fin (n-d) ≃ Fin n

variable {β : Type} (f : Fin d → Bits w → β)

def live (r : Bits n) : Prop :=
  ∀ i, ∃ y, y ≠ (pack e).symm r i ∧ f i y = f i ((pack e).symm r i)

open scoped Classical in
noncomputable def charge (G : Bits n → ℝ) (r : Bits n) :=
  if live e f r then |G r| else 0

theorem filter {b : ℝ} (hb : 0 ≤ b) (G : Bits n → ℝ)
    (h : ∀ x y : Fin d → Bits w, (∀ i, x i ≠ y i) → (∀ i, f i (y i) = f i (x i)) →
      (𝔼 s, |G (pack e (mix x y s))|) ≤ b) :
    (𝔼 r, charge e f G r) ≤ b := by
  classical
  choose π hp hf using fun i ↦ rotate_fibers (f i)
  rw [sampling e π (charge e f G)]
  refine Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_
  let y := fun i ↦ π i (x i)
  by_cases hd : ∀ i, x i ≠ y i
  · refine le_trans ?_ (h x y hd (fun i ↦ hp i _))
    refine Finset.expect_le_expect fun s _ ↦ ?_
    unfold charge
    split
    · exact le_rfl
    exact abs_nonneg _
  push Not at hd
  obtain ⟨i,hi⟩ := hd
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  have hn : ¬ live e f (pack e (mix x y s)) := by
    intro hl
    obtain ⟨z,hz,he⟩ := hl i
    have hi' : (pack e).symm (pack e (mix x y s)) i = x i := by simp [mix,← hi]
    rw [hi'] at hz he
    exact hz (hf i _ hi.symm z he.symm).symm
  rw [charge,ite_eq_right hn]
  exact hb

variable (U : Fin d → Bits w → Fin w)

def loc (r : Bits n) : Locations d w := fun i ↦ U i ((pack e).symm r i)

def anchor (i : Fin d) (x : Bits w) : Bits w :=
  fun j ↦ if j = U i x then !(x j) else x j

theorem anchor_eq (x : Fin d → Bits w) :
    flip e (loc e U (pack e x)) (pack e x) = pack e (fun i ↦ anchor U i (x i)) := by
  funext j
  obtain ⟨⟨i,t⟩,rfl⟩ := e.surjective j
  rw [flip_at,loc]
  simp [pack,anchor]

theorem different (i : Fin d) (x y : Bits w) (hne : x ≠ y)
    (he : anchor U i y = anchor U i x) : U i x ≠ U i y := by
  intro ha
  apply hne
  funext j
  have h := congrFun he j
  by_cases hj : j = U i y <;> simpa [anchor,ha,hj] using h.symm

variable (patches : Bits n → Fin d → Bits w → Fin (errorCount g n p) → ZMod q)

noncomputable def scoreAt (r : Bits n) :=
  let t := flip e (loc e U r) r
  Cube.response g p χ D r (patch e g p t r (patches t))

theorem adaptive {ε : ℝ} (he : 0 ≤ ε) (hc : ∀ E : BlockE, Controlled g p E χ D ε) :
    (𝔼 r, charge e (anchor U) (scoreAt e g p χ D U patches) r) ≤ ε + ε := by
  apply filter _ _ (add_nonneg he he)
  intro x y hd hy
  let t := pack e (fun i ↦ anchor U i (x i))
  let u := fun i ↦ U i (x i)
  let v := fun i ↦ U i (y i)
  have ht (s : Bits d) :
      flip e (loc e U (pack e (mix x y s))) (pack e (mix x y s)) = t := by
    rw [anchor_eq]
    apply congrArg (pack e)
    funext i
    cases h : s i <;> simp [mix,h,hy]
  have hu (s : Bits d) : loc e U (pack e (mix x y s)) = pick u v s := by
    funext i
    cases h : s i <;> simp [loc,mix,h,pick,u,v]
  have hr (s : Bits d) : flip e (pick u v s) t = pack e (mix x y s) := by
    rw [← hu s,← ht s,twice]
  have h := pair_bound e g p χ D hc t (patches t) u v
    (fun i ↦ different U i _ _ (hd i) (hy i))
  simp only [hr] at h
  simp only [scoreAt,ht]
  exact h

theorem deterministic {ε : ℝ} (he : 0 ≤ ε) (hc : ∀ E : BlockE, Controlled g p E χ D ε) :
    (𝔼 r, charge e (anchor U) (fun z ↦ residual e g p χ D z (loc e U z)) r) ≤ ε + ε := by
  have ha : scoreAt e g p χ D U 0 = fun z ↦ residual e g p χ D z (loc e U z) := by
    funext z
    simp [scoreAt,patch,residual,correction]
  rw [← ha]
  exact adaptive e g p χ D U 0 he hc

/-- A deterministic rule with no singleton fibers. Each bit of b may be
chosen separately for each block. -/
def rule (u v : Locations d w) (b : Bits d) (i : Fin d) (x : Bits w) :=
  if x (u i) = b i then u i else v i

theorem everywhere (u v : Locations d w) (b : Bits d) (hu : ∀ i, u i ≠ v i)
    (r : Bits n) : live e (anchor (rule u v b)) r := by
  intro i
  let x := (pack e).symm r i
  let y := fun j ↦ if j = u i ∨ j = v i then !(x j) else x j
  change ∃ z, z ≠ x ∧ anchor (rule u v b) i z = anchor (rule u v b) i x
  refine ⟨y,?_,?_⟩
  · intro h
    have ht := congrFun h (u i)
    simp [y] at ht
  funext j
  by_cases hj : j = u i ∨ j = v i
  · rcases hj with rfl | rfl <;> cases hx : x (u i) <;> cases hb : b i <;>
      simp [anchor,rule,y,hx,hb,hu i,(hu i).symm]
  push Not at hj
  simp [anchor,rule,y,hj.1,hj.2]
  split_ifs <;> simp_all

theorem exact_rule {ε : ℝ} (he : 0 ≤ ε) (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (u v : Locations d w) (b : Bits d) (hu : ∀ i, u i ≠ v i) :
    (𝔼 r, |residual e g p χ D r (loc e (rule u v b) r)|) ≤ ε + ε := by
  classical
  simpa only [charge,everywhere e u v b hu,ite_true] using
    deterministic e g p χ D (rule u v b) he hc

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

structure Policy (k : ℕ) where
  grid : Grid k
  choose : Fin (cubic k) → Bits (length k) → Fin (length k)
  add : Bits (dimension k) → Fin (cubic k) → Bits (length k) →
    Fin (count k) → ZMod (modulus k)

noncomputable def test {k : ℕ} (A : ViewObserver k) (L : Policy k) :=
  charge L.grid (anchor L.choose)
    (scoreAt L.grid (native k) (publicSamples k) (fresh k) A L.choose L.add)

theorem uniform (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ δ : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (δ k)) ∧
      ∀ k (A : ViewObserver k), Within P k A → ∀ L : Policy k, (𝔼 r, test A L r) ≤ δ k := by
  obtain ⟨ε,hε,hu⟩ := uniform_menu P 1 hl
  refine ⟨_,negligible_ofReal_add hε hε,?_⟩
  intro k A hA L
  have hc : ∀ u : LayoutAt cubic k, Controlled (native k) (publicSamples k) u
      (fresh k) A (ε k) := by
    intro u x b
    exact hu k _ hA u (fun _ ↦ x) (fun _ ↦ b) (fun _ ↦ ⟨0,by simp⟩)
  have he := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hc (Prefix.splitAt (Block.fits k)) 0 0)
  exact adaptive L.grid _ _ _ _ L.choose L.add he hc

theorem nonneg {k : ℕ} (A : ViewObserver k) (L : Policy k) (r : Bits (dimension k)) :
    0 ≤ test A L r := by
  unfold test charge
  split
  · exact abs_nonneg _
  exact le_rfl

variable {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
  (N R : Polynomial ℕ) (L : ∀ k, Fin (N.eval k) → Policy k)

noncomputable def original (k : ℕ) :=
  fun r ↦ Cube.response (native k) (publicSamples k) (fresh k) (D k) r 0

/-- The successful index may depend on the entire secret. The functions
inside each policy have no computational restriction. -/
theorem genuine_on (hl : Hard cubic) (hd : Small D P)
    (S : ∀ k, Finset (Bits (dimension k)))
    (hs : ∀ k, ∀ r ∈ S k, ∃ j, |original D k r| ≤
      ((R.eval k : ℕ) : ℝ) * test (D k) (L k j) r) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 r, if r ∈ S k then |original D k r| else 0)) := by
  obtain ⟨δ,hδ,h⟩ := uniform P hl
  refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_polynomial_mul hδ N) R)
  intro k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (b := 𝔼 r, (R.eval k : ℕ) * ∑ j, test (D k) (L k j) r)
    (Finset.expect_le_expect fun r _ ↦ ?_) ?_
  · split
    next hr =>
      obtain ⟨j,hj⟩ := hs k r hr
      exact hj.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i ↦ test (D k) (L k i) r)
          (fun i _ ↦ nonneg _ _ _) (Finset.mem_univ j)) (Nat.cast_nonneg _))
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ nonneg _ _ _)
  rw [← Finset.mul_expect,Finset.expect_sum_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun j _ ↦ h k _ (hd k) (L k j)).trans ?_
  simp

theorem security_of_cover (hl : Hard cubic) (hd : Small D P)
    (hs : ∀ k r, ∃ j, |original D k r| ≤ ((R.eval k : ℕ) : ℝ) * test (D k) (L k j) r) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  refine negligible_of_le ?_ (genuine_on D N R L hl hd (fun _ ↦ Finset.univ)
    (fun k r _ ↦ hs k r))
  intro k
  apply ENNReal.ofReal_le_ofReal
  simp only [genuine_gap,Finset.mem_univ,ite_true,original]
  exact Finset.abs_expect_le _ _

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Labels.Needle.Fibers
