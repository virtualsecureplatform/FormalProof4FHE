import FormalProof4FHE.LWE.GSWOneCircularNativeMenuSpan

/-! # Average cost of conditional tests under ordinary binary LWE -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMenu
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (response observeBody body upperPart)
open NativeFixedBody (test fixed uniform)
open GSWQuadraticPreimageGSW
open NativeSketch (deviation residual centered charge total)
open NativeHints (reserve translated expose)

/-! ## A mean cost for conditional response functions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))
local notation "Flow" => Bits (dimension k) → Equiv.Perm (Correction.Affine.Body k)
local notation "Phase" => Bits (dimension k) → Correction.Affine.Body k
local notation "S" => StoredParity.Circuit.wires k

local notation "Test" => ViewObserver k

def Local (f : Test) (C : Phase) (B : Flow) (b : Body) (a r : ℝ) :=
  0 ≤ a ∧ ∃ (L H : Type) (_ : Fintype L) (_ : Fintype H) (_ : Nonempty H),
    (Fintype.card (L × H) : ℝ) ≤ r ∧
    ∃ (i : Ks → L) (A : L → Mask) (v : L → Body) (x : L → H → Body), ∀ s,
      C s + b - B s b = binaryEmbed s ᵥ* A (i s) + v (i s) ∧
        Spans k f (B s b) (x (i s)) a

def Cheap (f : Test) (C : Phase) (J : ℝ) :=
  ∃ (B : Flow) (a r : Body → ℝ), (∀ b, Local k f C B b (a b) (r b)) ∧
    (𝔼 b, a b * (r b / (quota k:ℝ) + 1)) ≤ J

theorem price (P : Polynomial ℕ) {ε : ℝ} (he : Limit k ((NativeFixedBody.budget P).eval k) ε)
    (hε : 0 ≤ ε) (p : Fin N) (f : Test) (hf : Mixture S f (P.eval k)) (C : Phase)
    (B : Flow) (b : Body) {a r : ℝ} (hl : Local k f C B b a r) :
    (𝔼 s, charge k p f C B b s) ≤ a * (r / (quota k:ℝ) + 1) * ε := by
  obtain ⟨ha,L,H,_,_,_,hr,i,A,v,x,h⟩ := hl
  let u := fun s ↦ C s + b - B s b
  choose j hj using fun s ↦ extremal k p f s (u s) b (B s b) (x (i s)) (h s).2
  let y := fun l : L × H ↦ test k p b (x l.1 l.2) f
  let z := fun l : L × H ↦ (-A l.1,v l.1)
  have hm := many k he hε (fun s ↦ (i s,j s)) z y
    (fun _ ↦ NativeFixedBody.gates k P f hf _ _ _) hr
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm ha)
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ (hj s).trans ?_
  unfold u
  rw [(h s).1]
  simp only [NativeSketch.residual,fixed,NativeHints.translate_body,bias,z,y,NativeFixedBody.ideal_eq,le_refl]

theorem finite (P : Polynomial ℕ) {ε : ℝ} (he : Limit k ((NativeFixedBody.budget P).eval k) ε)
    (hε : 0 ≤ ε) (f : Test) (hf : Mixture S f (P.eval k)) (C : Phase)
    {J : ℝ} (h : Cheap k f C J) : total k f C ≤ (N:ℝ) * J * ε := by
  obtain ⟨B,a,r,ha,hr⟩ := h
  refine (NativeSketch.collect k f C B).trans ?_
  have h₁ (p : Fin N) (_ : p ∈ Finset.univ) :
      (𝔼 b, 𝔼 s, charge k p f C B b s) ≤ J * ε := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr hε)
    rw [Finset.expect_mul]
    exact Finset.expect_le_expect fun b _ ↦ price k P he hε p f hf C B b (ha b)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
    using Finset.sum_le_sum h₁

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe gadgetBlock)

def Approx (f : Test) (J δ : ℝ) :=
  ∃ C : Phase, Cheap k f C J ∧ ∀ s, |observe k f s s - observeBody k f s (C s)| ≤ δ

theorem family (hl : Hard dimension) (P J : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) {δ : ℕ → ℝ} (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (ha : ∀ᶠ i in atTop, Approx i (f i) ((J.eval i:ℕ):ℝ) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,h₀,hε,ht⟩ := limit hl (NativeFixedBody.budget P)
  obtain ⟨η,hη,hu⟩ := NativeSketch.base_bound hl P
  have hs : negligible (fun i ↦ ENNReal.ofReal
      ((dimension i:ℝ) * ((J.eval i:ℕ):ℝ) * ε i)) := by
    simpa only [Polynomial.eval_mul,size_eq,Nat.cast_mul] using scaled (size*J) hε
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add hδ hs) hη)
  filter_upwards [ht,hu,ha] with i hi hv h
  obtain ⟨C,hC,hc⟩ := h
  apply ENNReal.ofReal_le_ofReal
  refine (NativeHints.actual_le _ _).trans ((NativeSketch.comparison i _ _ hc).trans ?_)
  exact add_le_add (add_le_add le_rfl (finite i P hi (h₀ i) _ (hf i) _ hC)) (hv _ (hf i))

end

/-! ## Charging the mean number of visible response patterns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

local notation "Test" => ViewObserver k

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe gadgetBlock)

local notation "L₀" => NativeHints.Label k T
local notation "C" => (fun s ↦ body k T s + upperPart k T s)
local notation "B" => (fun s ↦ Equiv.addRight (upperPart k T s))
variable {X : Type}

noncomputable def patterns (K : Body → X) (b : Body) : Finset X :=
  Finset.univ.image (fun s ↦ K (b + upperPart k T s))

noncomputable def volume (K : Body → X) :=
  𝔼 b, ((patterns k T K b).card:ℝ)

theorem local_card (f : Test) (K : Body → X) (hf : NativeHints.Reads k T K f) (b : Body) :
    Local k f C B b 1 ((Fintype.card L₀:ℝ) * (patterns k T K b).card) := by
  let H := patterns k T K b
  let h : Ks → H := fun s ↦ ⟨K (b + upperPart k T s),Finset.mem_image.mpr
    ⟨s,Finset.mem_univ _,rfl⟩⟩
  let x : H → Body := fun l ↦ b + upperPart k T (Function.invFun h l)
  refine ⟨zero_le_one,L₀,H,inferInstance,inferInstance,⟨h (fun _ ↦ false)⟩,?_,
    NativeHints.record k T,fun l ↦ (gadgetBlock k * NativeHints.linear k T l).transpose,
    fun _ ↦ 0,fun _ ↦ x,?_⟩
  · rw [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
  intro s
  constructor
  · simp only [Equiv.coe_addRight,body,NativeHints.proxy,mulVec_mulVec,vecMul_transpose]
    abel
  refine one k f _ x (h s) ?_
  have he : expose k T (b + upperPart k T s) = expose k T (x (h s)) := by
    unfold x
    rw [NativeHints.expose_add,NativeHints.expose_add,NativeHints.cancel_upper,
      NativeHints.cancel_upper]
  have hy : K (b + upperPart k T s) = K (x (h s)) :=
    congrArg Subtype.val (show h s = h (Function.invFun h (h s)) from
      Function.apply_invFun_apply.symm)
  funext A
  simp only [Equiv.coe_addRight,centered,uniform,hf _ _ _ he hy]

theorem factor (ht : reserve k ≤ T.card) :
    Fintype.card L₀ * 2^(T.card - reserve k) = quota k := by
  have hn := Finset.card_le_univ T
  rw [Fintype.card_fin] at hn
  simp only [NativeHints.Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Finset.card_compl,Fintype.card_fin,← pow_add,quota,NativeSketch.capacity]
  congr 1
  omega

theorem average (f : Test) (K : Body → X) (hf : NativeHints.Reads k T K f)
    (ht : reserve k ≤ T.card) {J : ℝ}
    (h : volume k T K ≤ J * 2^(T.card - reserve k)) :
    Approx k f (J+1) (NativeHints.penalty k) := by
  refine ⟨C,?_,NativeHints.erase_lower k f T⟩
  refine ⟨B,fun _ ↦ 1,_,local_card k T f K hf,?_⟩
  simp only [one_mul,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_div,← Finset.mul_expect]
  refine add_le_add ?_ le_rfl
  rw [div_le_iff₀ (by unfold quota; positivity : 0 < (quota k:ℝ)),← factor k T ht,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm J]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem patterns_secure (hl : Hard dimension) (P J : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop,
      ∃ (U : Finset (Fin (dimension i))) (Y : Type) (K : Correction.Affine.Body i → Y),
        reserve i ≤ U.card ∧ NativeHints.Reads i U K (f i) ∧
          volume i U K ≤ ((J.eval i:ℕ):ℝ) * 2^(U.card - reserve i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply family hl P (J+1) f hf NativeHints.penalty_small
  filter_upwards [ha] with i hi
  obtain ⟨U,Y,K,hU,hf,hv⟩ := hi
  rw [Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one]
  exact average i U _ _ hf hU hv

theorem mem_patterns {K : Body → X} {b : Body} {x : X} :
    x ∈ patterns k T K b ↔ ∃ s : Ks, K (b + upperPart k T s) = x := by
  simp [patterns]

theorem extra (K : Body → X) {Y : Type} [Fintype Y] (G : Body → Y) :
    volume k T (fun b ↦ (K b,G b)) ≤ volume k T K * Fintype.card Y := by
  unfold volume
  rw [Finset.expect_mul]
  refine Finset.expect_le_expect fun b _ ↦ ?_
  have h : patterns k T (fun b ↦ (K b,G b)) b ⊆ patterns k T K b ×ˢ Finset.univ := by
    intro j hj
    obtain ⟨s,rfl⟩ := (mem_patterns k T).mp hj
    exact Finset.mem_product.mpr ⟨(mem_patterns k T).mpr ⟨s,rfl⟩,Finset.mem_univ _⟩
  rw [← Nat.cast_mul,← Finset.card_univ,← Finset.card_product]
  exact Nat.cast_le.mpr (Finset.card_le_card h)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMenu
