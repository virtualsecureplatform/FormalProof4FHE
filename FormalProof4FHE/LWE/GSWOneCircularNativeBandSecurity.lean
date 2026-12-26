import FormalProof4FHE.LWE.GSWOneCircularNativeBandPatterns

/-! # Logarithmic intervals on a reserved block of the original fresh key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBand
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (address relevant upperPart reserve expose)
open NativeRedact (change coarse cost)
open NativeMenu (volume patterns)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW

/-! ## Logarithmic choices for all high levels and reference words only -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)

variable (T : Finset (Fin (dimension k)))

local notation "Domain" => Fin (count k)
local notation "Columns" => Finset (Fin (count k))
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

open NativeHints (reference highCount)

def levels : Finset Level := Finset.univ.filter fun d ↦ cutoff k ≤ d.val

theorem levels_size : (levels k).card ≤ highCount k := by
  let F := fun d : Level ↦ d.val - cutoff k
  have h : (levels k).image F ⊆ Finset.range (highCount k) := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hj
    have he : d.val < width k := d.isLt
    have ht := (Finset.mem_filter.mp hd).2
    rw [Finset.mem_range]
    unfold F highCount
    omega
  have hi : Set.InjOn F (levels k : Set Level) := by
    intro i hi j hj h
    have ha := (Finset.mem_filter.mp hi).2
    have hb := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    unfold F at h
    omega
  simpa only [Finset.card_image_of_injOn hi,Finset.card_range] using Finset.card_le_card h

def all : Columns :=
  (T ×ˢ T ×ˢ levels k).image fun z ↦ levelRow k (z.1,z.2.1.succ) z.2.2

def references : Columns := (T ×ˢ T).image fun z ↦ reference k z.1 z.2

theorem covers (s : Ks) (c : Domain) (hc : upperPart k T s c ≠ 0) :
    c ∈ all k T := by
  obtain ⟨i,j,d,hi,hj,_,hd,rfl,_⟩ := support k T s c hc
  exact Finset.mem_image.mpr ⟨(i,j,d),by simp [hi,hj,levels,hd],rfl⟩

theorem reference_mem (i j : Fin N) (hi : i ∈ T) (hj : j ∈ T) :
    reference k i j ∈ references k T :=
  Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩

theorem all_size : (all k T).card ≤ T.card * (T.card * highCount k) := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_product]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (levels_size k))

theorem references_size : (references k T).card ≤ T.card * (T.card * 1) := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,mul_one]

def omitted (m : ℕ) := Nat.log 2 (4 * (T.card * m)) + 1

theorem fits (J : Columns) {m b : ℕ} (h : J.card ≤ T.card * (T.card * m))
    (ht : 2 * (reserve k + b) ≤ T.card) :
    Fits k T J (fun _ ↦ omitted k T m) b := by
  let r := T.card - (reserve k + b)
  apply constant_width k T J (r := r) (by unfold r; omega)
  calc
    _ ≤ 2 * (T.card * (T.card * m)) := Nat.mul_le_mul_left _ h
    _ ≤ 2 * (2*r * (T.card * m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by unfold r; omega))
    _ = r * (4 * (T.card * m)) := by ring
    _ ≤ r * 2^omitted k T m :=
      Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le

end

/-! ## Restoring the original responses with one interval per unordered pair -/

section

variable (k : ℕ)
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

local notation "Columns" => Finset (Fin (count k))

open NativeHints (reference highCount archive Edge)

def window (g : ℕ) (b : Body) (e : Edge k T) : Fin (2^g) :=
  ⟨(archive k T b e).val % 2^g, Nat.mod_lt _ (by positivity)⟩

theorem reference_all : references k T ⊆ all k T := by
  intro c hc
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hm
  refine Finset.mem_image.mpr ⟨(min i j,max i j,NativeHints.baseLevel k),?_,rfl⟩
  have hd : NativeHints.baseLevel k ∈ levels k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_refl _⟩
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact Finset.mem_product.mpr ⟨hi,Finset.mem_product.mpr ⟨hj,hd⟩⟩
  · rw [min_eq_right h,max_eq_left h]
    exact Finset.mem_product.mpr ⟨hj,Finset.mem_product.mpr ⟨hi,hd⟩⟩

theorem recover {J : Columns} (hJ : references k T ⊆ J)
    {g : ℕ} {b c : Body} (hl : window k T g b = window k T g c)
    (hh : read k J (fun _ ↦ g) b = read k J (fun _ ↦ g) c) :
    archive k T b = archive k T c := by
  funext e
  let i := e.val.1.val
  let j := e.val.2.val
  let u := reference k i j
  have hx : u ∈ J := hJ (reference_mem k T i j e.val.1.property e.val.2.property)
  have hj : level k u = cutoff k := by
    rw [level,show u = levelRow k (min i j,(max i j).succ) (NativeHints.baseLevel k) from rfl,
      NativeHints.address_pair]
    rfl
  have hm : (archive k T b e).val % 2^g = (archive k T c e).val % 2^g :=
    congrArg Fin.val (congrFun hl e)
  have ht : (archive k T b e).val / 2^g = (archive k T c e).val / 2^g := by
    have h := congrFun hh u
    simp only [read,ite_eq_left hx,hj,coarse] at h
    exact h
  exact Fin.ext ((Nat.mod_add_div _ _).symm.trans (by rw [hm,ht,Nat.mod_add_div]))

theorem complete {J : Columns} (hJ : references k T ⊆ J) (g : ℕ) :
    Function.Injective (fun b : Body ↦ (expose k T b,read k J (fun _ ↦ g) b,window k T g b)) := by
  intro b c h
  obtain ⟨he,h⟩ := Prod.mk.inj h
  obtain ⟨hh,hl⟩ := Prod.mk.inj h
  exact NativeHints.exposed_injective k T (Prod.ext he (recover k T hJ hl hh))

end

/-! ## Two projections of the original fresh key under native binary LWE -/

section

variable (k : ℕ)
local notation "N" => dimension k

variable (T : Finset (Fin (dimension k)))

open NativeHints (highCount)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

def block (b : ℕ) : Finset (Fin N) :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (2 * (reserve k+b)) N))

theorem size (b : ℕ) (hb : 2 * (reserve k+b) ≤ N) :
    (block k b).card = 2 * (reserve k+b) := by
  rw [block,Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left hb]

theorem block_room : ∀ᶠ i in atTop, 2 * (reserve i + reserve i) ≤ dimension i := by
  filter_upwards [NativeHints.room 2] with i hi
  rw [size_eq]
  omega

def Many (b : ℕ) (f : ViewObserver k) :=
  Reads k (block k b) (all k (block k b)) (fun _ ↦ omitted k (block k b) (highCount k)) b f

def Few (b : ℕ) (f : ViewObserver k) :=
  Reads k (block k b) (references k (block k b)) (fun _ ↦ omitted k (block k b) 1) b f

theorem secure (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop, ∃ b, 2 * (reserve i + b) ≤ dimension i ∧
      (Many i b (f i) ∨ Few i b (f i))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply family hl P f hf
  filter_upwards [ha] with i hi
  obtain ⟨b,hb,h|h⟩ := hi
  · exact ⟨_,_,_,_,fits i _ _ (all_size i _) (size i b hb).ge,h⟩
  exact ⟨_,_,_,_,fits i _ _ (references_size i _) (size i b hb).ge,h⟩

theorem high_words (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop, Many i (reserve i) (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply secure hl P f hf
  filter_upwards [ha,block_room] with i hi hr
  exact ⟨_,hr,.inl hi⟩

theorem reference_words (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop, Few i 0 (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply secure hl P f hf
  filter_upwards [ha,block_room] with i hi hr
  exact ⟨0,by omega,.inr hi⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBand
