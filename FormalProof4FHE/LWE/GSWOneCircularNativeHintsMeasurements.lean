import FormalProof4FHE.LWE.GSWOneCircularNativeHintsGates

/-! # Affine descriptions of the shifts visible to a given observer -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHints
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy

open BoundedMoment StoredParity.Circuit
open Mini.Remix (atRoot)
open GSWStoredSecurityView
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank gadgetBlock)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "pub" => publicSamples k
local notation "g" => native k

/-- The acceptance function after a body translation, with every mask available. -/
noncomputable def effect (d : ViewObserver k) (v : Y) :=
  fun (A : Mask) (b : Y) ↦ response k d A (b + v)

theorem effect_congr (d : ViewObserver k) (s : Ks) (v u t : Y)
    (h : effect k d u = effect k d t) :
    observeBody k d s (v + u) = observeBody k d s (v + t) := by
  rw [body_formula,body_formula]
  apply Finset.expect_congr rfl
  intro A _
  rw [trial,trial,PartialSearch.event,PartialSearch.event]
  apply congrArg (expectation _)
  funext e
  rw [← add_assoc,← add_assoc,add_right_comm _ u,add_right_comm _ t]
  exact congrFun (congrFun h A) _

/-- At most b bits choose an affine description of the residual shift.
Only equality of its effect on this observer is needed. -/
def Described (T : Finset (Fin N)) (d : ViewObserver k) (b : ℕ) :=
  ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ 2^b ∧
    ∃ (a : Ks → L) (A : L → Mask) (v : L → Y), ∀ s,
      effect k d (upperPart k T s) = effect k d (binaryEmbed s ᵥ* A (a s) + v (a s))

theorem extra_fit (T : Finset (Fin N)) {b l : ℕ} (hb : reserve k + b + l ≤ T.card)
    (L : Type) [Fintype L] (hc : Fintype.card L ≤ 2^b) :
    2 * (2^l * Fintype.card (Label k T × L)) ≤ NativeHints.budget k := by
  have hn := Finset.card_le_univ T
  rw [Fintype.card_fin] at hn
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))).trans ?_
  simp only [Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Finset.card_compl,
    Fintype.card_fin,← pow_add,← pow_succ',NativeHints.budget,remaining]
  apply Nat.pow_le_pow_right (by decide)
  unfold reserve at hb
  omega

def DescribedAt (d : ViewObserver k) (extra : ℕ := 0) :=
  ∃ (T : Finset (Fin N)) (b : ℕ), reserve k + b + extra ≤ T.card ∧ Described k T d b

noncomputable def actualGap (d : ViewObserver k) :=
  𝔼 s, |observe k d s s - observe k d s (blank k)|

theorem actual_le (d : ViewObserver k) :
    advantage g N pub (fresh k) d ≤ actualGap k d := by
  rw [advantage_eq,actualGap]
  exact Finset.abs_expect_le _ _

theorem approximation (d : ViewObserver k) {l : ℕ} (hf : DescribedAt k d l) :
    ∃ (L : Type) (_ : Fintype L), 2 * (2^l * Fintype.card L) ≤ NativeHints.budget k ∧
      ∃ (a : Ks → L) (A : L → Mask) (v : L → Y), ∀ s,
        |observe k d s s - observeBody k d s (binaryEmbed s ᵥ* A (a s) + v (a s))| ≤
          penalty k := by
  obtain ⟨T,b,hT,L,inst,hc,a,A,v,h⟩ := hf
  refine ⟨Label k T × L,inferInstance,extra_fit k T hT L hc,
    fun s ↦ (record k T s,a s),
    fun l ↦ (gadgetBlock k * linear k T l.1).transpose + A l.2,
    fun l ↦ v l.2,?_⟩
  intro s
  have hm := erase_lower k d T s
  rw [effect_congr k d s _ _ _ (h s),body,proxy,mulVec_mulVec] at hm
  rw [vecMul_add,vecMul_transpose,add_assoc]
  exact hm

theorem described_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ d : ViewObserver i,
        Mixture (StoredParity.Circuit.wires i) d (P.eval i) →
        DescribedAt i d → actualGap i d ≤ ε i := by
  obtain ⟨ε,he,h⟩ := affine_messages hl P
  refine ⟨_,negligible_ofReal_add penalty_small he,?_⟩
  filter_upwards [h] with i hi
  intro d hd hf
  obtain ⟨L,inst,hc,a,A,v,ha⟩ := approximation i d hf
  simp only [pow_zero,one_mul] at hc
  have he := hi L hc a A v (fun _ ↦ d) (fun _ ↦ hd)
  refine le_trans ?_ (add_le_add le_rfl he)
  conv_rhs => lhs; rw [← Finset.expect_const
    (s := Finset.univ (α := Bits (dimension i))) Finset.univ_nonempty (penalty i)]
  rw [← Finset.expect_add_distrib,actualGap]
  exact Finset.expect_le_expect fun s _ ↦
    (abs_sub_le _ _ _).trans (add_le_add (ha s) le_rfl)

theorem described_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, DescribedAt i (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  obtain ⟨ε,he,hu⟩ := described_bound hl P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hu] with i hi hh
  exact ENNReal.ofReal_le_ofReal ((actual_le i _).trans (hh _ (hd i) hi))

/-! ## Dense linear measurements of the remaining high levels -/

section

local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "alpha" => 2 ^ highCount k
/-- A public test can use all masks, the exposed coordinates, and K of the
original body. No restriction is imposed on the decision rule on those data. -/
def Reads {X : Type} (T : Finset (Fin N)) (K : Y → X) (d : ViewObserver k) :=
  ∀ (A : Mask) (b c : Y), expose k T b = expose k T c → K b = K c →
    response k d A b = response k d A c

theorem described_of_label {L : Type} [Fintype L] (T : Finset (Fin N)) (d : ViewObserver k)
    {b : ℕ} (hc : Fintype.card L ≤ 2^b) (a : Ks → L)
    (h : ∀ s t, a s = a t → effect k d (upperPart k T s) = effect k d (upperPart k T t)) :
    Described k T d b := by
  refine ⟨L,inferInstance,hc,a,fun _ ↦ 0,fun l ↦ upperPart k T (Function.invFun a l),?_⟩
  intro s
  rw [vecMul_zero,zero_add]
  exact h s _ Function.apply_invFun_apply.symm

theorem reads_effect {X : Type} [AddCommMonoid X] (T : Finset (Fin N)) (d : ViewObserver k)
    (K : Y →+ X) (h : Reads k T K d) (s : Ks) (v : Y)
    (he : expose k T v = 0) (ht : K (upperPart k T s) = K v) :
    effect k d (upperPart k T s) = effect k d v := by
  funext A b
  apply h A
  · rw [expose_add,expose_add,cancel_upper,he]
  rw [map_add,map_add,ht]

def short (x : R) : Fin (alpha) := ⟨x.val % (alpha),Nat.mod_lt _ (by positivity)⟩

theorem short_scaled (x : R) :
    stepSize * x = stepSize * ((short k x).val : R) := by
  have hz : ((alpha : ℕ) : R) * stepSize = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,highCount] using scale_zero k
  have he := congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div x.val (alpha))
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at he
  have hc := congrArg (fun z ↦ stepSize * z) he
  simp only [mul_add,← mul_assoc,mul_comm stepSize ((alpha : ℕ) : R),hz,zero_mul,add_zero] at hc
  exact hc.symm

abbrev Measurements (t : ℕ) := Affine.Body k →ₗ[R] (Fin t → R)

def units (T : Finset (Fin N)) (s : Ks) : Y :=
  -StoredParity.upper (cutoff k) (body k T s - StoredParity.signal g pub s)

theorem units_eq (T : Finset (Fin N)) (s : Ks) :
    upperPart k T s = stepSize • units k T s := by
  rw [upperPart,units,smul_neg]

theorem measured (T : Finset (Fin N)) (d : ViewObserver k) {t : ℕ}
    (K : Measurements k t) (h : Reads k T K d) :
    Described k T d (highCount k * t) := by
  let a := fun (s : Ks) (i : Fin t) ↦ short k (K (units k T s) i)
  have hc : Fintype.card (Fin t → Fin (alpha)) ≤ 2^(highCount k * t) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_mul]
  refine described_of_label k T d hc a ?_
  intro s u hu
  apply reads_effect k T d K.toAddMonoidHom h s _ (cancel_upper k T u)
  change K (upperPart k T s) = K (upperPart k T u)
  rw [units_eq,units_eq,map_smul,map_smul]
  funext j
  simp only [Pi.smul_apply,smul_eq_mul]
  exact (short_scaled k _).trans ((congrArg (fun z : Fin (alpha) ↦ stepSize * (z.val : R))
    (congrFun hu j)).trans (short_scaled k _).symm)

theorem measured_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ (T : Finset (Fin (dimension i))) (t : ℕ) (K : Measurements i t),
        reserve i + highCount i * t ≤ T.card ∧ Reads i T K (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply described_secure hl P d hd
  filter_upwards [h] with i hi
  obtain ⟨T,t,K,ht,hK⟩ := hi
  exact ⟨T,_,ht,measured i T _ K hK⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHints
