import FormalProof4FHE.LWE.GSWOneCircularSwitchSeparate
import FormalProof4FHE.LWE.GSWOneCircularReorderUpper

/-! # Conditional cancellations on overlapping blocks of the original secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction

section Finite
variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Body" => Fin M → ZMod q
local notation "Half" => BatchTranscript (ZMod q) d M

def reset (r : Bits n) : Body :=
  -(vecMul (binaryEmbed r) (Layout.affine g n p) + Layout.cross g n p (binaryEmbed r))

noncomputable def response (r : Bits n) (v : Body) :=
  complete g p χ D r v - complete g p χ D r (reset g p r)

theorem zero_phase (s : Bits d) (b : Bits (n-d)) :
    Restriction.internal e g p s + reset g p (join e Bool (s,b)) =
      phase g p (correction g p e b) s := by
  rw [phase_zero,reset,Restriction.internal,Restriction.shift,vecMul_add,
    Restriction.split,polar]
  abel

theorem genuine_gap :
    advantage g n p χ D = |𝔼 r : Bits n, response g p χ D r 0| := by
  rw [genuine g p D (whole n) χ,gapAt,disintegrate,zero_average g p D (whole n) χ]
  unfold response
  rw [Finset.expect_sub_distrib,← combine g p χ D (whole n) (fun _ ↦ 0),
    ← combine g p χ D (whole n) (reset g p)]
  simp only [joint,conditionalScore,add_zero,zero_phase]

theorem conditional (s : Bits d) (b : Bits (n-d)) (t : Half) :
    response g p χ D (join e Bool (s,b))
      (phase g p t s - Restriction.internal e g p s) =
      𝔼 B, sensitivity g p D e χ (pad e (correction g p e b) + exterior g p e b B)
        (t - correction g p e b) s := by
  have hz := zero_phase g p e s b
  rw [add_comm] at hz
  rw [response,← merge g p χ D e s b (phase g p t s),eq_sub_of_add_eq hz,
    ← merge g p χ D e s b (phase g p (correction g p e b) s),
    ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  simp only [conditionalScore,affine_score,sensitivity,← add_assoc,← pad_sum,sub_add_cancel]

theorem exterior_bound {ε : ℝ} (hc : Controlled g p e χ D ε)
    (b : Bits (n-d)) (t : Half) :
    (𝔼 s : Bits d, |response g p χ D (join e Bool (s,b))
      (phase g p t s - Restriction.internal e g p s)|) ≤ ε := by
  simp_rw [conditional]
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hc _ _

def covers (U : Groups M) : Prop :=
  ∀ j, j ∉ U → ordinary g p e j

def mask (U : Groups M) (t : Half) : Half :=
  (Matrix.of (fun i j ↦ if j ∈ U then t.1 i j else 0),fun j ↦ if j ∈ U then t.2 j else 0)

def erase (r : Bits n) (U : Groups M) : Body :=
  fun j ↦ if j ∈ U then reset g p r j else 0

theorem erase_phase (U : Groups M) (hu : covers g p e U) (s : Bits d) (b : Bits (n-d)) :
    erase g p (join e Bool (s,b)) U =
      phase g p (mask g p U (correction g p e b)) s - Restriction.internal e g p s := by
  funext j
  by_cases hj : j ∈ U
  · have he := congrFun (zero_phase g p e s b) j
    rw [Pi.add_apply,add_comm] at he
    simpa [erase,phase,mask,hj,vecMul,dotProduct] using eq_sub_of_add_eq he
  simp [erase,phase,mask,hj,vecMul,dotProduct,hu j hj s]

theorem erased_bound {ε : ℝ} (hc : Controlled g p e χ D ε)
    (U : Groups M) (hu : covers g p e U) :
    (𝔼 r : Bits n, |response g p χ D r (erase g p r U)|) ≤ ε := by
  let F := fun r ↦ |response g p χ D r (erase g p r U)|
  change (𝔼 r, F r) ≤ ε
  rw [← Fintype.expect_equiv (join e Bool) (fun x ↦ F (join e Bool x)) F (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  simp only [F,erase_phase g p e U hu]
  exact exterior_bound g p χ D e hc b _

variable {l : ℕ} (U : Fin l → Groups (errorCount g n p))

def dropSet (S : Groups l) := (Finset.univ \ S).biUnion U

noncomputable def value (r : Bits n) (S : Groups l) :=
  response g p χ D r (erase g p r (dropSet g p U S))

theorem top (r : Bits n) : value g p χ D U r Finset.univ = response g p χ D r 0 := by
  have he : erase g p r ∅ = 0 := by funext j; simp [erase]
  simp [value,dropSet,he]

variable (L : Fin l → Fin d ⊕ Fin (n-d) ≃ Fin n)
  (hu : ∀ i, covers g p (L i) (U i))
  {ε : ℝ} (hc : ∀ i, Controlled g p (L i) χ D ε)

include hu hc in
theorem proper (S : Groups l) (hs : S ≠ Finset.univ) :
    (𝔼 r, |value g p χ D U r S|) ≤ ε := by
  obtain ⟨i,_,hi⟩ := Finset.not_subset.mp (show ¬ Finset.univ ⊆ S from
    fun h ↦ hs (Finset.Subset.antisymm (Finset.subset_univ _) h))
  apply erased_bound g p χ D (L i) (hc i)
  intro j hj
  apply hu i j
  intro hj'
  exact hj (Finset.mem_biUnion.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,hj'⟩)

noncomputable def removed (r : Bits n) (S : Groups l) :=
  value g p χ D U r (Finset.univ \ S)

include hu hc in
theorem high_bound (t : ℕ) (ht : t^2 ≤ l) :
    (𝔼 r, |response g p χ D r 0 - upperPart 1 t (removed g p χ D U r)|) ≤
      (2*t:ℝ) * ε := by
  have he (r : Bits n) : removed g p χ D U r ∅ = response g p χ D r 0 := by
    simp only [removed,Finset.sdiff_empty,top]
  simp_rw [← he]
  refine upper_l1 _ (by simpa using ht) _ ?_
  intro S hs
  refine proper g p χ D U L hu hc _ ?_
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
  intro h
  have ha : i ∈ (Finset.univ : Groups l) \ S := by rw [h]; simp
  exact (Finset.mem_sdiff.mp ha).2 hi

structure Plan (n d : ℕ) (g : GSWGadget.Parameters q) (p : ℕ) where
  size : ℕ
  sets : Fin size → Groups (errorCount g n p)
  blocks : Fin size → Fin d ⊕ Fin (n-d) ≃ Fin n
  full : ∀ i, covers g p (blocks i) (sets i)
  order : ℕ
  fits : order^2 ≤ size

open scoped Classical in
noncomputable def minimal (L : Fin l → Fin d ⊕ Fin (n-d) ≃ Fin n) (t : ℕ) (ht : t^2 ≤ l) :
    Plan n d g p where
  size := l
  sets i := Finset.univ.filter fun j ↦ ¬ ordinary g p (L i) j
  blocks := L
  full := by
    intro i j hj
    simpa using hj
  order := t
  fits := ht

noncomputable def Plan.tail (A : Plan n d g p) (r : Bits n) :=
  upperPart 1 A.order (removed g p χ D A.sets r)

def agrees {m : ℕ} (x : Fin m → ℝ) (z : ℝ) :=
  z ≠ 0 ∧ ∀ i, |z - x i| ≤ |z| / 2

open scoped Classical in
noncomputable def keep {m : ℕ} (x : Fin m → ℝ) (z : ℝ) : ℝ :=
  if agrees x z then z else 0

theorem discard {m : ℕ} (x : Fin m → ℝ) (z : ℝ) :
    |z - keep x z| ≤ 2 * ∑ i, |z - x i| := by
  have hn : 0 ≤ ∑ i, |z - x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold keep
  split
  · rw [sub_self,abs_zero]; positivity
  next h =>
    rw [sub_zero]
    by_cases hz : z = 0
    · rw [hz,abs_zero]; positivity
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, |z - x i| ≤ |z| / 2 from
      fun ha ↦ h ⟨hz,ha⟩)
    have ha := Finset.single_le_sum (f := fun j ↦ |z - x j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
    linarith

noncomputable def residual {m : ℕ} (A : Fin m → Plan n d g p) (r : Bits n) :=
  keep (fun i ↦ Plan.tail g p χ D (A i) r) (response g p χ D r 0)

theorem simultaneous {m t : ℕ} (A : Fin m → Plan n d g p) (ht : ∀ i, (A i).order ≤ t)
    (hε : 0 ≤ ε)
    (hall : ∀ u : Fin d ⊕ Fin (n-d) ≃ Fin n, Controlled g p u χ D ε) :
    (𝔼 r, |response g p χ D r 0 - residual g p χ D A r|) ≤
      (2*m) * (2*t:ℝ) * ε := by
  let F := fun i r ↦ |response g p χ D r 0 - Plan.tail g p χ D (A i) r|
  refine le_trans (b := 𝔼 r, 2 * ∑ i, F i r) (Finset.expect_le_expect fun r _ ↦ ?_) ?_
  · exact discard (fun i ↦ Plan.tail g p χ D (A i) r) _
  rw [← Finset.mul_expect,Finset.expect_sum_comm,mul_assoc 2,mul_assoc 2]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans (b := ∑ _ : Fin m, (2*t:ℝ)*ε) (Finset.sum_le_sum fun i _ ↦ ?_) ?_
  · refine (high_bound g p χ D (A i).sets (A i).blocks (A i).full
      (fun j ↦ hall _) _ (A i).fits).trans ?_
    gcongr
    exact ht i
  simp [nsmul_eq_mul,mul_assoc]

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r m : ℕ → ℕ} {P : Polynomial ℕ}
  (D : ∀ k, ViewObserver k)
  (A : ∀ k, Fin (m k) → Plan (dimension k) (r k) (native k) (publicSamples k))

noncomputable def target (k : ℕ) :=
  |𝔼 s, residual (native k) (publicSamples k) (fresh k) (D k) (A k) s|

theorem approximation (hl : Hard r) (hd : Small D P)
    (N T : Polynomial ℕ) (hm : ∀ k, m k ≤ N.eval k)
    (ht : ∀ k i, (A k i).order ≤ T.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) - target D A k|) := by
  obtain ⟨ε,hε,hc⟩ := uniform_menu P 1 hl
  have hn : negligible (fun k ↦ ENNReal.ofReal (max (ε k) 0)) := by
    simpa [ENNReal.ofReal_max] using hε
  refine negligible_of_le ?_ (negligible_polynomial_mul hn ((2 * N) * (2 * T)))
  intro k
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_ofNat,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  apply ENNReal.ofReal_le_ofReal
  rw [genuine_gap,target]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  have he : 0 ≤ max (ε k) 0 := le_max_right _ _
  refine le_trans (simultaneous _ _ _ _ (A k) (ht k) he ?_) ?_
  · intro u a t
    exact (hc k _ (hd k) u (fun _ ↦ a) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)).trans (le_max_left _ _)
  gcongr
  exact hm k

theorem circular_iff (hl : Hard r) (hd : Small D P)
    (N T : Polynomial ℕ) (hm : ∀ k, m k ≤ N.eval k)
    (ht : ∀ k i, (A k i).order ≤ T.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target D A k)) := by
  have h := approximation D A hl hd N T hm ht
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

open scoped Classical in
noncomputable def mass (k : ℕ) :=
  𝔼 s, if agrees
    (fun i ↦ Plan.tail (native k) (publicSamples k) (fresh k) (D k) (A k i) s)
    (response (native k) (publicSamples k) (fresh k) (D k) s 0) then (1:ℝ) else 0

theorem target_le (k : ℕ) : target D A k ≤ mass D A k := by
  have hp (X : ProbComp Bool) : (Pr[= true | X]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  unfold target mass
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  unfold residual keep
  split
  · unfold response complete score
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
      (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩
  rw [abs_zero]

theorem security_of_rare (hl : Hard r) (hd : Small D P)
    (N T : Polynomial ℕ) (hm : ∀ k, m k ≤ N.eval k)
    (ht : ∀ k i, (A k i).order ≤ T.eval k)
    (ha : negligible (fun k ↦ ENNReal.ofReal (mass D A k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) :=
  (circular_iff D A hl hd N T hm ht).mpr
    (negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (target_le D A k)) ha)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube
