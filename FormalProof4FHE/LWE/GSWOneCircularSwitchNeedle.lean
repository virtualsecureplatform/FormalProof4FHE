import FormalProof4FHE.LWE.GSWOneCircularSwitchLabelChoice

/-! # Moving one bit in each block of the real encryption secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Labels.Needle
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction
open Separate Separate.Cube Separate.Cube.Adaptive.Threshold
open GSWStoredSecurityView GSWQuadraticPreimageGSW

variable {n d w q : ℕ} [NeZero q] (e : Fin d × Fin w ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "Body" => Fin (errorCount g n p) → ZMod q
local notation "BlockE" => Fin d ⊕ Fin (n-d) ≃ Fin n
abbrev Locations (d w : ℕ) := Fin d → Fin w

def flip (u : Locations d w) : Equiv.Perm (Bits n) where
  toFun r v := if (e.symm v).2 = u (e.symm v).1 then !(r v) else r v
  invFun r v := if (e.symm v).2 = u (e.symm v).1 then !(r v) else r v
  left_inv r := by funext v; simp; split <;> simp
  right_inv r := by funext v; simp; split <;> simp

theorem flip_at (u : Locations d w) (r : Bits n) (i : Fin d) (j : Fin w) :
    flip e u r (e (i,j)) = if j = u i then !(r (e (i,j))) else r (e (i,j)) := by
  simp [flip]

theorem twice (u : Locations d w) (r : Bits n) : flip e u (flip e u r) = r :=
  (flip e u).left_inv r

def pick (u v : Locations d w) (s : Bits d) : Locations d w := fun i ↦
  if s i then v i else u i

def patch (t r : Bits n) (F : Fin d → Bits w → Body) : Body :=
  (∑ i, F i ((pack e).symm r i)) - Layout.cross g n p (binaryEmbed r - binaryEmbed t)

theorem pair_bound {ε : ℝ} (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (t : Bits n) (F : Fin d → Bits w → Body)
    (u v : Locations d w) (hu : ∀ i, u i ≠ v i) :
    (𝔼 s, |Cube.response g p χ D (flip e (pick u v s) t)
      (patch e g p t (flip e (pick u v s) t) F)|) ≤ ε + ε := by
  let x := (pack e).symm (flip e u t)
  let y := (pack e).symm (flip e v t)
  have hd (i : Fin d) : x i ≠ y i := by
    intro h
    have he := congrFun h (u i)
    change flip e u t (e (i,u i)) = flip e v t (e (i,u i)) at he
    simp [flip_at,hu i] at he
  have hs (s : Bits d) : flip e (pick u v s) t = pack e (mix x y s) := by
    funext j
    obtain ⟨⟨i,k⟩,rfl⟩ := e.surjective j
    cases h : s i <;> simp [pack,mix,x,y,flip_at,pick,h]
  obtain ⟨U,hU⟩ := interpolate e g p x y hd F
  let T := tangent g p (binaryEmbed t)
  have ha (s : Bits d) :
      Cube.response g p χ D (flip e (pick u v s) t) (patch e g p t (flip e (pick u v s) t) F) =
      Edges.affine g p χ D (T + U) (pack e (mix x y s)) := by
    rw [hs,patch,(pack e).symm_apply_apply,← tangent_eq,← hU]
    unfold T Edges.affine
    simp [phase,vecMul_add]
    congr 2
    abel
  simp_rw [ha]
  exact mixture e g p χ D hc x y hd _

/-- No independence between the pairs is needed. Their joint law can depend on t. -/
theorem weighted {ε : ℝ} (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (t : Bits n) {α : Type} [Fintype α] (W : α → ℝ)
    (hw : ∀ a, 0 ≤ W a) (hs : ∑ a, W a = 1)
    (F : α → Fin d → Bits w → Body) (u v : α → Locations d w)
    (hu : ∀ a i, u a i ≠ v a i) :
    (∑ a, W a * 𝔼 s, |Cube.response g p χ D (flip e (pick (u a) (v a) s) t)
      (patch e g p t (flip e (pick (u a) (v a) s) t) (F a))|) ≤ ε + ε := by
  refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (pair_bound e g p χ D hc t (F a) (u a) (v a) (hu a)) (hw a)).trans ?_
  rw [← Finset.sum_mul,hs,one_mul]

/-- A permutation with no fixed points on each block gives a coupling
of two uniform location vectors. -/
theorem uniform_at [NeZero w] {ε : ℝ} (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (hw : 1 < w) (t : Bits n) (F : Fin d → Bits w → Body) :
    (𝔼 u : Locations d w, |Cube.response g p χ D (flip e u t)
      (patch e g p t (flip e u t) F)|) ≤ ε + ε := by
  let G := fun u ↦ |Cube.response g p χ D (flip e u t) (patch e g p t (flip e u t) F)|
  let next : Locations d w → Locations d w := fun u i ↦ u i + 1
  have hn (u : Locations d w) (i : Fin d) : u i ≠ next u i := by
    simp [next,hw.ne']
  have hid (s : Bits d) : (𝔼 u, G u) = 𝔼 u, G (pick u (next u) s) := by
    let P : Equiv.Perm (Locations d w) := Equiv.piCongrRight fun i ↦
      if s i then Equiv.addRight 1 else Equiv.refl _
    symm
    refine Fintype.expect_equiv P _ _ fun u ↦ congrArg G ?_
    funext i
    cases h : s i <;> simp [pick,next,P,Equiv.piCongrRight,h]
  change (𝔼 u, G u) ≤ _
  rw [← Fintype.expect_const (ι := Bits d) (𝔼 u, G u)]
  refine le_trans (Finset.expect_le_expect fun s _ ↦ (hid s).le) ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun u _ ↦
    pair_bound e g p χ D hc t F u (next u) (hn u)

def correction (u : Locations d w) (r : Bits n) : Body :=
  -Layout.cross g n p (binaryEmbed r - binaryEmbed (flip e u r))

def sign (r : Bits n) (j : Fin n) : ZMod q := if r j then 1 else -1

def selected (u : Locations d w) (j : Fin n) := (e.symm j).2 = u (e.symm j).1

instance (u : Locations d w) (j : Fin n) : Decidable (selected e u j) :=
  inferInstanceAs (Decidable ((e.symm j).2 = u (e.symm j).1))

omit [NeZero q] in
theorem coefficient (u : Locations d w) (r : Bits n) (j : Fin n) :
    (binaryEmbed r - binaryEmbed (flip e u r) : Fin n → ZMod q) j =
      if selected e u j then sign r j else 0 := by
  cases h : r j <;> by_cases hj : (e.symm j).2 = u (e.symm j).1 <;>
    simp [sign,selected,flip,binaryEmbed,h,hj]

theorem control (u : Locations d w) (r : Bits n) (c : Fin (columns g n)) (j : Fin n)
    (hc : (fullLayout g n).coordinate c = some j) :
    correction e g p u r (Fin.natAdd p c) =
      if j ≠ encryptedIndex g c ∧ selected e u (encryptedIndex g c) ∧ selected e u j
      then (fullLayout g n).weight c * sign r (encryptedIndex g c) * sign r j else 0 := by
  unfold correction
  erw [Pi.neg_apply]
  by_cases hj : j = encryptedIndex g c
  · simp [Layout.cross,quadratic,hc,hj,dotProduct,mulVec]
  simp [Layout.cross,quadratic,hc,hj,dotProduct,mulVec,mul_ite,-Pi.sub_apply]
  by_cases hi : selected e u (encryptedIndex g c) <;> by_cases hk : selected e u j <;>
    simp [-Pi.sub_apply,coefficient,hi,hk]
  ring

theorem public_zero (u : Locations d w) (r : Bits n) (j : Fin p) :
    correction e g p u r (Fin.castAdd (columns g n) j) = 0 := by
  unfold correction
  erw [Pi.neg_apply]
  simp [Layout.cross]

theorem body_zero (u : Locations d w) (r : Bits n) (c : Fin (columns g n))
    (hc : (fullLayout g n).coordinate c = none) :
    correction e g p u r (Fin.natAdd p c) = 0 := by
  unfold correction
  erw [Pi.neg_apply]
  simp [Layout.cross,quadratic,hc,dotProduct,mulVec]

noncomputable def residual (r : Bits n) (u : Locations d w) :=
  Cube.response g p χ D r (correction e g p u r)

theorem average [NeZero w] {ε : ℝ} (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (hw : 1 < w) :
    (𝔼 r, 𝔼 u, |residual e g p χ D r u|) ≤ ε + ε := by
  rw [Finset.expect_comm]
  have hv (u : Locations d w) :
      (𝔼 r, |residual e g p χ D r u|) =
        𝔼 t, |Cube.response g p χ D (flip e u t) (patch e g p t (flip e u t) 0)| := by
    symm
    refine Fintype.expect_equiv (flip e u) _ _ fun t ↦ ?_
    simp [residual,patch,correction,twice]
  simp_rw [hv]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun t _ ↦ uniform_at e g p χ D hc hw t 0

/-- The density may depend on the encryption secret and the locations
together, even if the locations have now become correlated. -/
theorem energy [NeZero w] {ε : ℝ} (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (hw : 1 < w) (W : Bits n → Locations d w → ℝ) :
    (𝔼 r, 𝔼 u, |W r u * residual e g p χ D r u|)^2 ≤
      (𝔼 r, 𝔼 u, (W r u)^2) * (ε + ε) := by
  let X := Bits n × Locations d w
  let f := fun z : X ↦ |W z.1 z.2|
  let h := fun z : X ↦ |residual e g p χ D z.1 z.2|
  have ha := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f h
  have hb : (𝔼 z, (h z)^2) ≤ ε + ε := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
    refine le_trans ?_ (average e g p χ D hc hw)
    refine Finset.expect_le_expect fun r _ ↦ Finset.expect_le_expect fun u _ ↦ ?_
    have hl (A : ProbComp Bool) : (Pr[= true | A]).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
    have hr : |residual e g p χ D r u| ≤ 1 := by
      unfold residual Cube.response complete score
      rw [abs_sub_le_iff]
      exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hl _),
        (sub_le_self _ ENNReal.toReal_nonneg).trans (hl _)⟩
    exact pow_le_of_le_one (abs_nonneg _) hr (by decide)
  have ht := ha.trans (mul_le_mul_of_nonneg_left hb
    (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _))
  unfold X at ht
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at ht
  simp only [f,h,sq_abs] at ht
  simpa only [abs_mul] using ht

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)

theorem uniform (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ δ : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (δ k)) ∧
      ∀ k (A : ViewObserver k), Within P k A → ∀ (E : Grid k) (t : Bits (dimension k))
        (F : Fin (cubic k) → Bits (length k) → Fin (count k) → ZMod (modulus k)),
      (𝔼 u : Locations (cubic k) (length k),
        |Cube.response (native k) (publicSamples k) (fresh k) A (flip E u t)
          (patch E (native k) (publicSamples k) t (flip E u t) F)|) ≤ δ k := by
  obtain ⟨ε,hε,hu⟩ := uniform_menu P 1 hl
  refine ⟨_,negligible_ofReal_add hε hε,?_⟩
  intro k A hA E t F
  have hw : 1 < length k := by
    unfold length
    have : 0 < (k+1)^2 := by positivity
    omega
  have : NeZero (length k) := ⟨by omega⟩
  refine uniform_at E _ _ _ _ ?_ hw t F
  intro u x b
  exact hu k _ hA u (fun _ ↦ x) (fun _ ↦ b) (fun _ ↦ ⟨0,by simp⟩)

theorem tilted (E : ∀ k, Grid k)
    (W : ∀ k, Bits (dimension k) → Locations (cubic k) (length k) → ℝ)
    (Q : Polynomial ℕ) (hl : Hard cubic) (hd : Small D P)
    (hq : ∀ k, (𝔼 r, 𝔼 u, (W k r u)^2) ≤ ((Q.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal
      (𝔼 r, 𝔼 u, |W k r u *
        residual (E k) (native k) (publicSamples k) (fresh k) (D k) r u|)) := by
  obtain ⟨ε,hε,hu⟩ := uniform_menu P 1 hl
  apply SearchFiber.decay_of_square _ (fun _ ↦ Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)
  refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_ofReal_add hε hε) Q)
  intro k
  have hw : 1 < length k := by
    unfold length
    have : 0 < (k+1)^2 := by positivity
    omega
  have : NeZero (length k) := ⟨by omega⟩
  have hc : ∀ u : LayoutAt cubic k, Controlled (native k) (publicSamples k) u
      (fresh k) (D k) (ε k) := by
    intro u x b
    exact hu k _ (hd k) u (fun _ ↦ x) (fun _ ↦ b) (fun _ ↦ ⟨0,by simp⟩)
  have he := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hc (Prefix.splitAt (Block.fits k)) 0 0)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact (energy (E k) _ _ _ _ hc hw (W k)).trans
    (mul_le_mul_of_nonneg_right (hq k) (add_nonneg he he))

/-- Bound the actual, unmodified conditional gap on every secret where
a weighted collection of the sparse changes recovers its magnitude. -/
theorem genuine_on (E : ∀ k, Grid k)
    (W : ∀ k, Bits (dimension k) → Locations (cubic k) (length k) → ℝ)
    (Q : Polynomial ℕ) (hl : Hard cubic) (hd : Small D P)
    (hq : ∀ k, (𝔼 r, 𝔼 u, (W k r u)^2) ≤ ((Q.eval k : ℕ) : ℝ))
    (S : ∀ k, Finset (Bits (dimension k)))
    (hs : ∀ k, ∀ r ∈ S k,
      |Cube.response (native k) (publicSamples k) (fresh k) (D k) r 0| ≤
        𝔼 u, |W k r u * residual (E k) (native k) (publicSamples k) (fresh k) (D k) r u|) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 r, if r ∈ S k then
      |Cube.response (native k) (publicSamples k) (fresh k) (D k) r 0| else 0)) := by
  refine negligible_of_le ?_ (tilted D E W Q hl hd hq)
  intro k
  apply ENNReal.ofReal_le_ofReal
  refine Finset.expect_le_expect fun r _ ↦ ?_
  split
  · exact hs k r ‹_›
  exact Finset.expect_nonneg fun _ _ ↦ abs_nonneg _

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Labels.Needle
