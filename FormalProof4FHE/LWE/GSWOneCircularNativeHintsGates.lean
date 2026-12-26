import FormalProof4FHE.LWE.GSWOneCircularNativeHintsExpose

/-! # Linear observations of stored bodies with all masks retained -/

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
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)

section

local notation "M" => count k
local notation "W" => width k

open Mini.Remix.Roll.Wet.Public (uniformRate)
local notation "Obs" => HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "S" => StoredParity.Circuit.wires k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe observe_mark observe_blank
  accepted zero_bound toZero difference discrepancy blank original)
open Tangent.Clique.Direct.Complement (zero_score real_score)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "O" => StoredParity.Circuit.View k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (Index Products LinearPart
  product levelRow gadgetBlock signal_product at_level at_public message replaceMessage)
local notation "Y" => Fin (count k) → ZMod (modulus k)

open GSWQuadraticPreimageGSW
abbrev BodyMap := Affine.Body k →ₗ[R] Affine.Body k

local notation "loadView" => unpack (native k) (publicSamples k) (n := N)

def exposed (T : Finset (Fin N)) : BodyMap k where
  toFun := expose k T
  map_add' := expose_add k T
  map_smul' := by
    intro z b
    funext j
    obtain ⟨r,t,h⟩ := expose_word k T j
    simp only [Pi.smul_apply,h,smul_eq_mul,RingHom.id_apply]
    ring

def transform (F : BodyMap k) : O → Obs :=
  fun x ↦ ((loadView x).1,F (loadView x).2)

def filtered (F : BodyMap k) (d : ViewObserver k) : ViewObserver k :=
  fun x ↦ d (save (transform k F x))

theorem filtered_save (F : BodyMap k) (d : ViewObserver k) (A : Mask) (b : Y) :
    filtered k F d (save (A,b)) = d (save (A,F b)) := by
  simp only [filtered,transform,unpack,readView_storeTranscript]

theorem filter_invariant (F : BodyMap k) (T : Finset (Fin N))
    (h : ∀ s, F (upperPart k T s) = 0) (d : ViewObserver k) :
    Invariant k T (filtered k F d) := by
  intro s A b
  rw [response,response,filtered_save,filtered_save,map_add,h,add_zero]

theorem load_size : BatchSize S W (fun x : O ↦ loadView x) 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
  · intro j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨(none,j,u),rfl⟩,rfl⟩

def wordCost (i : ℕ) := count i * (scaleCost (width i) + adder (width i))

theorem transform_size (F : BodyMap k) : BatchSize S W (transform k F) (wordCost k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hu := load_size k
  constructor
  · intro i j
    exact (hu.mask i j).budget (Nat.zero_le _)
  intro j
  let L := LinearMap.toMatrix' F
  have he (x : O) : (transform k F x).2 j =
      ∑ i, L j i * (loadView x).2 i := by
    rw [transform,← LinearMap.toMatrix'_mulVec F]
    rfl
  simp_rw [he]
  have h := sum hq (fun i x ↦ L j i * (loadView x).2 i)
    (fun i ↦ times hq (hu.body i) (L j i)) Finset.univ
  simpa only [Finset.card_univ,Fintype.card_fin,zero_add,wordCost,scaleCost] using h

/-! ## Security after linear preprocessing under the native circuit assumption -/

noncomputable def filterPoly (B : Polynomial ℕ) :=
  let w := (Polynomial.X + 1)^2
  let a := w*(4*w+2)
  (size+1)*rowPolynomial*w*(rowPolynomial*(w*(2*a)+a)) + B

theorem filter_eval (B : Polynomial ℕ) : (filterPoly B).eval k =
    (N+1)*M*W*wordCost k + B.eval k := by
  simp only [filterPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem filter_gates (F : BodyMap k) (B : Polynomial ℕ) (d : ViewObserver k)
    (hd : Mixture S d (B.eval k)) :
    Mixture S (filtered k F d) ((filterPoly B).eval k) := by
  let G := fun x ↦ save (transform k F x)
  have he : pull G S = pull (transform k F) (signals k) := by
    unfold StoredParity.Circuit.wires stored pull G signals
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  have hg : Builds S (pull G S) ((N+1)*M*W*wordCost k) := by
    rw [he]
    exact bundle (transform_size k F)
  rw [filter_eval]
  obtain ⟨I,inst,μ,f,hp,h1,hf,ha⟩ := hd
  refine ⟨I,inst,μ,fun i ↦ f i ∘ G,hp,h1,?_,fun x ↦ ha (G x)⟩
  intro i
  have hr := (hf i).subst G
  rw [show pull G {f i} = {f i ∘ G} from Set.image_singleton] at hr
  exact .series hg hr

theorem linear_secure (hl : Hard dimension) (B : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d B) (F : ∀ i, BodyMap i) (T : ∀ i, Finset (Fin (dimension i)))
    (hT : ∀ᶠ i in atTop, reserve i ≤ (T i).card)
    (h : ∀ᶠ i in atTop, ∀ s, F i (upperPart i (T i) s) = 0) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (filtered i (F i) (d i)))) := by
  refine invariant_secure hl (filterPoly B) _ (fun i ↦ filter_gates i (F i) B _ (hd i)) T hT ?_
  filter_upwards [h] with i hi
  exact filter_invariant i (F i) (T i) hi _

theorem exposed_secure (hl : Hard dimension) (B : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d B) (T : ∀ i, Finset (Fin (dimension i)))
    (hT : ∀ᶠ i in atTop, reserve i ≤ (T i).card) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (filtered i (exposed i (T i)) (d i)))) :=
  linear_secure hl B d hd _ T hT (.of_forall fun i ↦ cancel_upper i (T i))

end

/-! ## The scaled reference preserves exactly its low digits -/

section

local notation "W" => width k

open Mini.Remix.Roll.Wet.Public (uniformRate)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe observe_mark observe_blank
  accepted zero_bound toZero difference discrepancy blank original)
open Tangent.Clique.Direct.Complement (zero_score real_score)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (Index Products LinearPart
  product levelRow gadgetBlock signal_product at_level at_public message replaceMessage)
local notation "Y" => Fin (count k) → ZMod (modulus k)

open GSWQuadraticPreimageGSW
local notation "anchorScale" => (2 : ZMod (modulus k)) ^ (width k - cutoff k)
def highCount (i : ℕ) := width i - cutoff i

theorem full_range : 2^highCount k * 2^cutoff k = modulus k := by
  rw [highCount,← pow_add,Nat.sub_add_cancel (show cutoff k ≤ W from Nat.sub_le _ _)]
  unfold modulus
  rfl

theorem high_count (hk : 1 ≤ k) : highCount k = 2*(k+1) := by
  unfold highCount width cutoff scale
  have h : 2*(k+1) ≤ (k+1)^2 := by nlinarith
  omega

theorem scaled_val (x : R) :
    (anchorScale * x).val = 2^highCount k * (x.val % 2^cutoff k) := by
  have h : anchorScale * x = ((2^highCount k * x.val : ℕ) : R) := by
    simp [highCount]
  rw [h,ZMod.val_natCast,← Nat.mul_mod_mul_left,full_range]

def top (x : R) : Fin (2^highCount k) :=
  ⟨x.val / 2^cutoff k, (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^cutoff k)).mpr
    (by rw [full_range]; exact x.val_lt)⟩

theorem split_reference (x : R) :
    (anchorScale * x).val / 2^highCount k + 2^cutoff k * (top k x).val = x.val := by
  rw [scaled_val,Nat.mul_div_cancel_left _ (by positivity)]
  exact Nat.mod_add_div _ _

theorem reference_unique {x y : R} (hl : anchorScale * x = anchorScale * y)
    (hh : top k x = top k y) : x = y := by
  apply ZMod.val_injective
  have he := split_reference k x
  rw [hl,hh,split_reference] at he
  exact he.symm

abbrev Edge (T : Finset (Fin N)) := {e : ↥T × ↥T // e.1.val < e.2.val}

def archive (T : Finset (Fin N)) (b : Y) (e : Edge k T) : Fin (2^highCount k) :=
  top k (b (reference k e.val.1.val e.val.2.val))

theorem recover_anchor (T : Finset (Fin N)) {b c : Y} (hb : expose k T b = expose k T c)
    (hc : archive k T b = archive k T c) {i j : Fin N} (hi : i ∈ T) (hj : j ∈ T)
    (hne : i ≠ j) : b (reference k i j) = c (reference k i j) := by
  have h (a u : Fin N) (ha : a ∈ T) (hu : u ∈ T) (hlt : a < u) :
      b (reference k a u) = c (reference k a u) := by
    have he := congrFun hb (reference k a u)
    rw [expose_anchor k T _ a u ha hu hlt,expose_anchor k T _ a u ha hu hlt] at he
    exact reference_unique k he (congrFun hc ⟨(⟨a,ha⟩,⟨u,hu⟩),hlt⟩)
  rcases lt_or_gt_of_ne hne with ht|ht
  · exact h i j hi hj ht
  simpa only [reference,min_comm j i,max_comm j i] using h j i hj hi ht

/-! ## Restoring the entire body with one short digit per reserved pair -/

theorem exposed_injective (T : Finset (Fin N)) :
    Function.Injective (fun b ↦ (expose k T b,archive k T b)) := by
  intro b c he
  obtain ⟨hb,hc⟩ := Prod.mk.inj he
  funext i
  have h := congrFun hb i
  unfold expose at h
  cases ha : address k i with
  | none => rw [ha] at h; exact h
  | some a =>
    rw [ha] at h
    by_cases ht : relevant k T a
    · have hr := recover_anchor k T hb hc ht.1 ht.2.1 ht.2.2.1
      simp only [ite_eq_left ht] at h
      by_cases hi : i = reference k a.1 a.2.1
      · rw [hi]
        exact hr
      rw [ite_eq_right hi,ite_eq_right hi,hr] at h
      exact sub_left_inj.mp h
    simpa only [ite_eq_right ht] using h

theorem edge_card (T : Finset (Fin N)) : Fintype.card (Edge k T) = T.card.choose 2 := by
  let P : ↥T × ↥T → Prop := fun e ↦ e.1.val < e.2.val
  let Rvs : ↥T × ↥T → Prop := fun e ↦ e.2.val < e.1.val
  let f : Subtype P ≃ Subtype Rvs :=
    ⟨fun e ↦ ⟨e.val.swap,e.property⟩,fun e ↦ ⟨e.val.swap,e.property⟩,
      fun _ ↦ rfl,fun _ ↦ rfl⟩
  have he := Fintype.card_congr f
  rw [Fintype.card_subtype,Fintype.card_subtype] at he
  have ha : (Finset.univ.filter P) ∪ Finset.univ.filter Rvs = (Finset.univ : Finset ↥T).offDiag := by
    ext e
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_offDiag,P,Rvs,← ne_iff_lt_or_gt,ne_eq,Subtype.val_inj]
  have hd : Disjoint (Finset.univ.filter P) (Finset.univ.filter Rvs) := by
    apply Finset.disjoint_left.mpr
    intro e h1 h2
    exact (Finset.mem_filter.mp h1).2.not_gt (Finset.mem_filter.mp h2).2
  have hh := congrArg Finset.card ha
  rw [Finset.card_union_of_disjoint hd,Finset.offDiag_card,Finset.card_univ,Fintype.card_coe,
    ← he] at hh
  change Fintype.card (Subtype P) = _
  rw [Fintype.card_subtype,Nat.choose_two_right,Nat.mul_sub_left_distrib,mul_one,← hh]
  unfold P
  omega

theorem archive_card (T : Finset (Fin N)) :
    Fintype.card (Edge k T → Fin (2^highCount k)) = 2^(highCount k * T.card.choose 2) := by
  rw [Fintype.card_fun,Fintype.card_fin,edge_card,pow_mul]

/-- One explicit choice of the reserved coordinates. -/
def firstBlock : Finset (Fin N) :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (reserve k) N))

theorem block_size : ∀ᶠ i in atTop, (firstBlock i).card = reserve i := by
  filter_upwards [HelperEntropy.half_space] with i hi
  rw [firstBlock,Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left]
  rw [reserve,dim_formula i]
  omega

theorem canonical_secure (hl : Hard dimension) (B : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d B) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (filtered i (exposed i (firstBlock i)) (d i)))) :=
  exposed_secure hl B d hd firstBlock (block_size.mono fun _ h ↦ h.ge)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHints
