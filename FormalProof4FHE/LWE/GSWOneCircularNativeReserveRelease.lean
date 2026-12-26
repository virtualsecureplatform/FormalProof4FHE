import FormalProof4FHE.LWE.GSWOneCircularNativeReserveBound

/-! # Guessing one parity with the whole marked batch and a short hint summary -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeReserve
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)

open NativePad (length base hint test rate Test Efficient)
open NativeUnit (unitAt)
open LeftoverHash (binarySubsetSum)
open NativeDouble (free same label response table)
open NativeHints (reserve)
open NativeBias (uniform_average)
open Mini.Remix (atRoot smaller)

/-! ## Guessing a hint bit with the complete marked batch -/

section

variable (k : ℕ)
local notation "Obs" => HelperEntropy.Observation k
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
open NativeBit (fill even oddWeight)
open IntervalCover.Circuit.Gates.Decode (complement)

abbrev Pick := (Cmat) → Fin (dimension k)
abbrev Select := (Cmat) → Finset (Fin (dimension k))

theorem invert {X : Type} {S : Signals X} {A : X → ProbComp Bool} {r : ℕ}
    (ha : Mixture S A r) :
    Mixture S (fun x ↦ (! ·) <$> A x) (r+1) := by
  obtain ⟨I,hI,p,f,hp,ht,hf,he⟩ := ha
  refine ⟨I,hI,p,fun i x ↦ !(f i x),hp,ht,fun i ↦ ?_,fun x ↦ ?_⟩
  · exact .series (hf i) (.gate (Set.mem_singleton _) (Set.mem_singleton _)
      (fun a _ ↦ !a))
  have hn (a : Bool) : Sketch.accept (pure (!a)) =
      1 - Sketch.accept (pure a) := by cases a <;> simp [Sketch.accept]
  change Pr[= true | (! ·) <$> A x].toReal = _
  rw [probOutput_not_map,Bool.not_true,complement,he]
  simp only [hn,mul_sub,mul_one,Finset.sum_sub_distrib,ht]

/-- The observer gets the batch, C and the full hint with the chosen
low bit replaced by one. It returns true to predict an even word. -/
def query (I : Pick k) (F : Test k) : Test k :=
  fun x ↦ F (x.1,x.2.1,fill k (I x.2.1) x.2.2)

def check (I : Pick k) (F : Test k) : Test k :=
  fun x ↦ if even k (I x.2.1) x.2.2 then query k I F x else (! ·) <$> query k I F x

def game (I : Pick k) (F : Test k) : ProbComp Bool :=
  NativeDouble.sample k id >>= check k I F

theorem efficient (P : Polynomial ℕ) (I : ∀ i, Pick i)
    (F : ∀ i, Test i) (hf : Efficient F P) :
    Efficient (fun i ↦ check i (I i) (F i)) (P+1) := by
  intro i C h
  rw [Polynomial.eval_add,Polynomial.eval_one]
  have hm := hf i C (fill i (I i C) h)
  by_cases he : even i (I i C) h
  · obtain ⟨J,hJ,p,f,hp,ht,hh,hu⟩ := hm
    refine ⟨J,hJ,p,f,hp,ht,fun j ↦ (hh j).budget (Nat.le_succ _),fun X ↦ ?_⟩
    simp only [NativePad.slice,check,ite_eq_left he,query]
    exact hu X
  have hv : NativePad.slice i (check i (I i) (F i)) C h =
      fun X ↦ (! ·) <$> NativePad.slice i (F i) C (fill i (I i C) h) X := by
    funext X
    simp only [NativePad.slice,check,ite_eq_right he,query]
  rw [hv]
  exact invert hm

theorem check_score (I : Pick k) (F : Test k) (C : Cmat) (h : V) (X : Obs) :
    label k (check k I F) C h X =
      NativeBit.sign k (I C) h * label k (query k I F) C h X + oddWeight k (I C) h := by
  simp only [label,check,NativeBit.sign,oddWeight]
  split
  · simp
  rw [probOutput_not_map,Bool.not_true,complement,Sketch.accept]
  ring

theorem fair (I : Pick k) (F : Test k) (C : Cmat) (X : Obs) :
    (𝔼 h, label k (check k I F) C h X) = 1/2 := by
  let a := fun h ↦ label k F C h X
  have he := NativeBit.pair_mean k (I C) a a
  simp only [ite_self,sub_self,Finset.expect_const Finset.univ_nonempty] at he
  have hu : (𝔼 h, oddWeight k (I C) h) = 1/2 := by
    unfold oddWeight
    rw [NativeBit.odd_mean k (I C) (fun _ ↦ 1)]
    exact NativeBit.balanced k (I C)
  simp only [check_score,Finset.expect_add_distrib,hu]
  change (𝔼 h, NativeBit.sign k (I C) h * a (fill k (I C) h)) + 1/2 = _
  rw [he,zero_add]

theorem uniform (I : Pick k) (F : Test k) :
    score ($ᵗ (NativePad.Sample k)) (check k I F) = 1/2 := by
  rw [NativePad.uniform_eq]
  have he (C : Cmat) (h : V) :
      NativePad.average k (check k I F) C h = 𝔼 X, label k (check k I F) C h X := by
    simp only [NativePad.average,score,PartialSearch.event,NativePad.slice,label,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  simp_rw [he,Finset.expect_comm (s := (Finset.univ : Finset (V)))
    (t := (Finset.univ : Finset Obs)),fair]
  simp

theorem judged {L : Type} {I : Pick k} {F : Test k} {p : (Cmat) → (V) → L} {b : ℕ}
    (hf : Factors k b p (query k I F)) :
    Factors k (b+1) p (check k I F) := by
  obtain ⟨J,hJ,A,B,hb,he⟩ := hf
  refine ⟨J ⊕ Unit,inferInstance,fun C l X ↦ Sum.elim (A C l X) (fun _ ↦ 1),
    fun C ↦ Sum.elim (fun j h ↦ NativeBit.sign k (I C) h * B C j h)
      (fun _ h ↦ oddWeight k (I C) h),?_,fun C h X ↦ ?_⟩
  · rw [Fintype.card_sum,Fintype.card_unit,pow_succ]
    have : 0 < 2^b := by positivity
    omega
  rw [check_score,he,Fintype.sum_sum_type,Finset.mul_sum]
  simp only [Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,one_mul]
  exact congrArg (· + oddWeight k (I C) h)
    (Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)

def Allows (I : Pick k) (F : Test k) :=
  ∃ (L : Type) (_ : Fintype L) (p : (Cmat) → (V) → L) (b : ℕ),
    Factors k b p (query k I F) ∧ Leaves k (b+1) p

theorem bit_secure (hl : Hard dimension) (P : Polynomial ℕ) (I : ∀ i, Pick i)
    (F : ∀ i, Test i) (hf : Efficient F P) (h : ∀ᶠ i in atTop, Allows i (I i) (F i)) :
    negligible (fun i ↦ ENNReal.ofReal |Pr[= true | game i (I i) (F i)].toReal - 1/2|) := by
  have he : ∀ᶠ i in atTop, Keeps i (check i (I i) (F i)) := by
    filter_upwards [h] with i hi
    obtain ⟨L,hL,p,b,hf,hp⟩ := hi
    exact ⟨L,hL,p,b+1,judged i hf,hp⟩
  have ht := secure hl _ _ (efficient P I F hf) he
  simp_rw [uniform] at ht
  exact ht

end

/-! ## Public high digits with a short summary of the withheld low digits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Sets" => Finset (Fin (dimension k))
open NativeBit (fill even oddWeight)
open IntervalCover.Circuit.Gates.Decode (complement)
def erase (U : Sets) (h : V) : V :=
  fun i ↦ if i ∈ U then fill k i h i else h i

theorem erase_eq (U : Sets) (h g : V) (hs : same k U h g) :
    erase k U g = erase k U h := by
  funext i
  specialize hs i
  by_cases hi : i ∈ U
  · have ha := NativeBit.keeps k i h i
    have hb := NativeBit.keeps k i g i
    have hc := NativeBit.full k i h
    have hd := NativeBit.full k i g
    simp only [Finset.mem_singleton,ite_true] at ha hb
    rw [ite_eq_left hi] at hs
    unfold NativeBit.even at hc hd
    simp only [erase,ite_eq_left hi]
    apply ZMod.val_injective
    omega
  rw [ite_eq_right hi] at hs
  simpa only [erase,ite_eq_right hi] using hs.symm

theorem erase_fill (U : Sets) (i : Fin N) (h : V) :
    erase k U (fill k i h) = erase k (insert i U) h := by
  have he : erase k (insert i U) h = erase k (insert i U) (fill k i h) := by
    apply erase_eq
    intro j
    have hj := NativeBit.keeps k i h j
    by_cases hji : j = i
    · subst j
      simpa using hj
    rw [ite_eq_right (by simpa using hji : j ∉ ({i} : Sets))] at hj
    rw [hj]
    split <;> rfl
  rw [he]
  funext j
  by_cases hji : j = i
  · subst j
    have hh : fill k i (fill k i h) = fill k i h :=
      NativeBit.constant_on_pairs k i (NativeBit.keeps k i h)
    simp only [erase,hh,Finset.mem_insert_self,ite_self]
  simp [erase,hji]

def disclose {J : Type} (U : Select k) (a : (Cmat) → (V) → J)
    (f : (Cmat) → (V) → J → Obs → ProbComp Bool) : Test k :=
  fun x ↦ f x.2.1 (erase k (U x.2.1) x.2.2) (a x.2.1 x.2.2) x.1

theorem disclosure {J : Type} [Fintype J] {b : ℕ} (I : Pick k) (U : Select k)
    (a : (Cmat) → (V) → J) (ha : Fintype.card J ≤ 2^b)
    (f : (Cmat) → (V) → J → Obs → ProbComp Bool)
    (hu : ∀ C, Enough k (b+1) (insert (I C) (U C)).card) :
    Allows k I (disclose k U a f) := by
  let p := fun (C : Cmat) ↦ erase k (insert (I C) (U C))
  refine ⟨V,inferInstance,p,b,?_,fun C h ↦ ⟨_,hu C,erase_eq k _ h⟩⟩
  refine summary k p _ (fun C h ↦ a C (fill k (I C) h)) ha
    (fun C z j X ↦ Pr[= true | f C z j X].toReal) (fun C h X ↦ ?_)
  simp only [label,query,disclose,erase_fill,p]

def release (U : Select k) (F : Test k) : Test k :=
  fun x ↦ F (x.1,x.2.1,erase k (U x.2.1) x.2.2)

theorem released (I : Pick k) (U : Select k) (F : Test k)
    (hu : ∀ C, Enough k 1 (insert (I C) (U C)).card) :
    Allows k I (release k U F) :=
  disclosure k (b := 0) I U (fun _ _ ↦ ()) (by simp) (fun C h _ X ↦ F (X,C,h)) hu

theorem release_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (I : ∀ i, Pick i) (U : ∀ i, Select i) (F : ∀ i, Test i) (hf : Efficient F P)
    (h : ∀ᶠ i in atTop, ∀ C, Enough i 1 (insert (I i C) (U i C)).card) :
    negligible (fun i ↦ ENNReal.ofReal
      |Pr[= true | game i (I i) (release i (U i) (F i))].toReal - 1/2|) := by
  apply bit_secure hl P I _ (fun i C h ↦ hf i C (erase i (U i C) h))
  filter_upwards [h] with i hi
  exact released i (I i) (U i) (F i) hi

theorem disclosure_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (I : ∀ i, Pick i) (U : ∀ i, Select i) {J : ℕ → Type} [∀ i, Fintype (J i)]
    (b : ℕ → ℕ) (a : ∀ i, (Fin (length i) → Fin (dimension i) → ZMod (base i)) →
      (Fin (dimension i) → ZMod (base i)) → J i)
    (f : ∀ i, (Fin (length i) → Fin (dimension i) → ZMod (base i)) →
      (Fin (dimension i) → ZMod (base i)) → J i → HelperEntropy.Observation i → ProbComp Bool)
    (hf : ∀ i C h j, Mixture (HelperEntropy.signals i) (f i C h j) (P.eval i))
    (h : ∀ᶠ i in atTop, Fintype.card (J i) ≤ 2^(b i) ∧
      ∀ C, Enough i (b i+1) (insert (I i C) (U i C)).card) :
    negligible (fun i ↦ ENNReal.ofReal
      |Pr[= true | game i (I i) (disclose i (U i) (a i) (f i))].toReal - 1/2|) := by
  apply bit_secure hl P I (fun i ↦ disclose i (U i) (a i) (f i))
    (fun i C h ↦ hf i C (erase i (U i C) h) (a i C h))
  filter_upwards [h] with i hi
  exact disclosure i (I i) (U i) (a i) hi.1 (f i) hi.2

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeReserve
