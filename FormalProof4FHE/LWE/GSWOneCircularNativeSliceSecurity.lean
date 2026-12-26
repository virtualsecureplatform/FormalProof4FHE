import FormalProof4FHE.LWE.GSWOneCircularNativeSliceEncoding

/-! # Security from random restrictions of a response -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSlice
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open NativeProtocol (undo Efficient disclosed)
open NativeCube (Room Enough lowBits Dual PullsBack)
open NativeBias (correlated independentMean orbitBits)
open NativeHybrid (Accurate Certified error)
variable (k : ℕ) {u r b : ℕ} {I : Type} [Fintype I]
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "Observers" => Finset (Fin (dimension k)) → ViewObserver k
local notation "Half" => (1/2:ℝ)^k

theorem constant {a : ℝ} (h : |a| ≤ 1) :
    Dual r (2^b) (fun _ : Bits u ↦ a) :=
  NativeCube.dual_mono (NativeCube.dual_constant h) (one_le_pow₀ (by norm_num))

theorem orbit_range (E : Observers) (X : Obs) (s : Ks) :
    0 ≤ orbitBits k E X s ∧ orbitBits k E X s ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,(le_abs_self _).trans (NativeProtocol.orbit_bound k E X _)⟩

def Rare (σ : I → Bits u → Ks) (F : Scores) (P : (Bits u → ℝ) → Prop) (δ : ℝ) :=
  ∀ X, (𝔼 i, if P (F X ∘ σ i) then (0:ℝ) else 1) ≤ δ

theorem rare_mono {σ : I → Bits u → Ks} {F : Scores} {δ : ℝ}
    {P Q : (Bits u → ℝ) → Prop} (h : Rare k σ F P δ) (hp : ∀ f, P f → Q f) :
    Rare k σ F Q δ := by
  intro X
  refine le_trans (Finset.expect_le_expect fun i _ ↦ ?_) (h X)
  split_ifs with hQ hP hP
  · exact le_rfl
  · exact zero_le_one
  · exact False.elim (hQ (hp _ hP))
  · exact le_rfl

theorem bracket_of_rare {σ : I → Bits u → Ks} {E : Observers} {δ : ℝ}
    (h : Rare k σ (orbitBits k E) (Dual r (2^b)) δ) :
    Bracket k r b σ (orbitBits k E) δ := by
  let A := orbitBits k E
  let good := fun (i : I) X ↦ Dual r (2^b) (A X ∘ σ i)
  let fill := fun (a : ℝ) (i : I) (X : Obs) ↦ if good i X then A X else fun _ ↦ a
  have hf (a : ℝ) (ha : |a| ≤ 1) (i : I) (X : Obs) :
      Dual r (2^b) (fill a i X ∘ σ i) := by
    unfold fill
    split
    next hp => exact hp
    · exact constant ha
  refine ⟨fill 0,fill 1,hf 0 (by norm_num),hf 1 (by norm_num),?_,?_⟩
  · intro i X x
    by_cases hi : good i X
    · simp [fill,hi,A]
    · simpa only [fill,ite_eq_right hi] using orbit_range k E X (σ i x)
  · intro X
    refine le_trans (Finset.expect_le_expect fun i _ ↦ ?_) (h X)
    change (𝔼 x, (fill 1 i X (σ i x) - fill 0 i X (σ i x))) ≤ if good i X then 0 else 1
    by_cases hi : good i X <;> simp [fill,hi,Finset.expect_const Finset.univ_nonempty]

theorem bracket_of_protocol {σ : I → Bits u → Ks} {E : Observers} {δ : ℝ}
    (h : Rare k σ (orbitBits k E) (NativeHybrid.Protocol r b) δ) :
    Bracket k r b σ (orbitBits k E) δ :=
  bracket_of_rare k (rare_mono k h (fun _ hp ↦ NativeHybrid.protocol_dual hp))

def Restricted (E : Observers) (δ : ℝ) :=
  ∃ (u r b : ℕ) (I : Type) (_ : Fintype I) (_ : Nonempty I) (σ : I → Bits u → Ks),
    (∀ i, PullsBack im (σ i)) ∧ Uniform σ ∧
    Room u (r+1) (NativeAux.bits k) b k ∧ Enough k (r+1) ∧
    Bracket k r b σ (orbitBits k E) δ

theorem certified {E : Observers} {δ : ℝ} (h : Restricted k E δ) :
    Certified k E (Half + Half + δ) := by
  obtain ⟨u,r,b,I,hI,hne,σ,hs,hu,hr,hh,ha⟩ := h
  exact ⟨r+1,hh,bracket_bound k hs hu hr ha⟩

theorem disclosure_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (E : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (he : ∀ i, Efficient i (E i) (P.eval i)) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, Restricted i (E i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (E i))) :=
  NativeHybrid.disclosure_secure hl P E he (fun i ↦ (1/2:ℝ)^i + (1/2:ℝ)^i + δ i)
    (negligible_ofReal_add (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      DiscreteGaussianTail.half_pow_negligible) hδ)
    (h.mono fun i hi ↦ certified i hi)

theorem original_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, Restricted i (undo i (d i)) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) :=
  NativeHybrid.original_secure hl P d hd (fun i ↦ (1/2:ℝ)^i + (1/2:ℝ)^i + δ i)
    (negligible_ofReal_add (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      DiscreteGaussianTail.half_pow_negligible) hδ)
    (h.mono fun i hi ↦ certified i hi)

/-! ## Fixing almost all pattern bits before asking polynomial questions -/

def freeCount (r : ℕ) :=
  4^(r+1) * (NativeAux.bits k + (k+1)^4 + k + 1)

theorem free_room (r : ℕ) :
    Room (freeCount k r) (r+1) (NativeAux.bits k) ((k+1)^4) k := by
  rw [Room,← mul_pow,show (2:ℕ)*2 = 4 by decide]
  exact le_rfl

theorem free_upper (r : ℕ) :
    freeCount k r ≤ (4^(r+1) * (NativeCube.constantFactor+1)) * (k+1)^4 := by
  have he : NativeAux.bits k + k + 1 ≤ NativeCube.constantFactor * (k+1)^4 :=
    le_trans (by unfold NativeAux.bits; omega) (HelperEntropy.projection_le k)
  unfold freeCount
  rw [mul_assoc,add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (by omega)

theorem vanishing_fraction (r c : ℕ) :
    ∀ᶠ i in atTop, c * freeCount i r ≤ dimension i := by
  let a := 4^(r+1) * (NativeCube.constantFactor+1)
  filter_upwards [eventually_ge_atTop (c*a)] with i hi
  refine (Nat.mul_le_mul_left c (free_upper i r)).trans ?_
  change c * (a * (i+1)^4) ≤ _
  rw [← mul_assoc,dim_formula]
  calc
    _ ≤ (i+1) * (i+1)^4 := Nat.mul_le_mul_right _ (hi.trans (Nat.le_succ _))
    _ = (i+1)^5 := by ring
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

abbrev Positions (r : ℕ) :=
  (Fin (freeCount k r) ⊕ Fin (dimension k - freeCount k r)) ≃ Fin (dimension k)

theorem positions_exist (r : ℕ) : ∀ᶠ i in atTop, Nonempty (Positions i r) := by
  filter_upwards [vanishing_fraction r 1] with i hi
  rw [one_mul] at hi
  exact ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)⟩

def RandomRestriction (r : ℕ) (E : Observers) (δ : ℝ) :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (π : V → Positions k r)
    (f : V → Bits (freeCount k r) → Bits (dimension k - freeCount k r)),
    Rare k (fun p : V × Bits (dimension k - freeCount k r) ↦ extend (π p.1) (f p.1) p.2)
      (orbitBits k E) (NativeHybrid.Protocol r ((k+1)^4)) δ

theorem random_restricted {E : Observers} {δ : ℝ} (hr : NativeCube.FitsDegree k r)
    (h : RandomRestriction k r E δ) : Restricted k E δ := by
  obtain ⟨V,hV,hne,π,f,h⟩ := h
  refine ⟨_,_,_,_,inferInstance,inferInstance,_,?_,?_,free_room k r,
    NativeCube.fits_offset k r hr, bracket_of_protocol k h⟩
  · exact fun p ↦ systematic_lift im (extend_systematic _ _ _)
  · exact uniform_mix (fun v ↦ extend (π v) (f v)) (fun _ ↦ extend_uniform _ _)

theorem random_original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (r : ℕ) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, RandomRestriction i r (undo i (d i)) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply original_secure hl P d hd δ hδ
  filter_upwards [h,NativeCube.fixed_degree r] with i hi hr
  exact random_restricted i hr hi

def FixedRestriction (r : ℕ) (E : Observers) (δ : ℝ) :=
  ∃ π : Positions k r, Rare k (fun y x ↦ join π (x,y))
    (orbitBits k E) (NativeHybrid.Protocol r ((k+1)^4)) δ

theorem fixed_restricted {E : Observers} {δ : ℝ} (hr : NativeCube.FitsDegree k r)
    (h : FixedRestriction k r E δ) : Restricted k E δ := by
  obtain ⟨π,h⟩ := h
  refine ⟨_,_,_,_,inferInstance,inferInstance,_,?_,?_,free_room k r,
    NativeCube.fits_offset k r hr, bracket_of_protocol k h⟩
  · exact fun y ↦ by
      apply systematic_lift
      intro j
      exact ⟨π (.inl j),fun x ↦ by simp [join]⟩
  · intro F
    have he := Fintype.expect_equiv (join π) (fun p ↦ F (join π p)) F (fun _ ↦ rfl)
    rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm] at he
    exact he.symm

theorem fixed_original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (r : ℕ) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, FixedRestriction i r (undo i (d i)) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply original_secure hl P d hd δ hδ
  filter_upwards [h,NativeCube.fixed_degree r] with i hi hr
  exact fixed_restricted i hr hi

end FormalProof4FHE.LWE.GSWOneCircular.NativeSlice
