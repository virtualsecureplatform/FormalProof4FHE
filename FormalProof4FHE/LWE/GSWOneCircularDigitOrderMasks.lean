import FormalProof4FHE.LWE.GSWOneCircularDigitOrderLabels

/-! # Splitting the mask by the row and column under study -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.DigitOrder

open Security GSWSelfKey Prediction GSWSampling GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open DigitSlice (Noises Observers Secure)

/-! ## Splitting a mask with a charge only for the overlapping entries -/

section

open IntervalBits (out)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open DigitSlice (maskAt)

variable (k : ℕ)
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

open NativeFixedBody (patch)
local notation "Cut" => Fin (dimension k) → Fin (count k) → Bool

def splice (P : Cut) (A B : Mask) : Mask :=
  Matrix.of fun r c ↦ if P r c then A r c else B r c

/-- Both sides know every same-key response. The predicate selects the
entries of the mask that come from the first side. -/
def Split (F : Fun) (P : Cut) (t : ℕ) :=
  ∀ y : Body, Tree (Mask) (Mask) t (fun A B ↦ F (splice k P A B,y))

def bitsAt (P : Cut) (c : Col) := Finset.univ.filter fun i ↦ P i c = true

def wordsAt (P : Cut) (i : Pos) := Finset.univ.filter fun c ↦ P i c = false

def overlap (P : Cut) (i : Pos) (c : Col) :=
  W * (wordsAt k P i).card + (bitsAt k P c).card

variable (P : Fin (dimension k) → Fin (count k) → Bool) (i : Fin (dimension k)) (c : Fin (count k))

def encodeBits (x : Ks) (u : bitsAt k P c) := x u.val
def encodeWords (z : Body) (u : wordsAt k P i) := z u.val

def fillBits (x : bitsAt k P c → Bool) : Ks :=
  fun r ↦ if h : r ∈ bitsAt k P c then x ⟨r,h⟩ else false

def fillWords (z : wordsAt k P i → R) : Body :=
  fun a ↦ if h : a ∈ wordsAt k P i then z ⟨a,h⟩ else 0

theorem overlap_card :
    Fintype.card (wordsAt k P i → R) * Fintype.card (bitsAt k P c → Bool) =
      2 ^ overlap k P i c := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  simp only [overlap,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,ZMod.card,
    hq,pow_add,pow_mul]

def marked (j : ℕ) (A : Mask) (z : Body) (x : Ks) : Mask :=
  A + maskAt k c ((2:R)^j • (binaryEmbed x : V)) + patch k i z

theorem split_marked (j : ℕ) (A : Mask) (z : Body) (x : Ks) :
    splice k P (marked k i c j A z (fillBits k P c (encodeBits k P c x)))
      (marked k i c j A (fillWords k P i (encodeWords k P i z)) x) =
      marked k i c j A z x := by
  ext r a
  simp only [splice,Matrix.of_apply,marked,Matrix.add_apply]
  cases h : P r a
  · simp only [Bool.false_eq_true,ite_false]
    by_cases hr : r = i
    · subst r
      have ha : a ∈ wordsAt k P i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      simp [patch,fillWords,encodeWords,ha]
    simp [patch,Pi.single_eq_of_ne hr]
  simp only [ite_true]
  by_cases ha : a = c
  · subst a
    have hr : r ∈ bitsAt k P c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    simp [maskAt,binaryEmbed,fillBits,encodeBits,hr]
  simp [maskAt,Pi.single_eq_of_ne ha]

end

/-! ## A separate comparison tree at every required product -/

section

open IntervalBits (out)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open DigitSlice (maskAt)

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Level" => Fin (width k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

open NativeFixedBody (patch)
local notation "Cut" => Fin (dimension k) → Fin (count k) → Bool

/-- The split can be chosen separately for each required row and column. -/
def Permitted (F : Fun) (i : Pos) (c : Col) (b : ℕ) :=
  ∃ (P : Cut) (t : ℕ), overlap k P i c + charge k t ≤ b ∧ Split k F P t

theorem witness {F : Fun} {i : Pos} {c : Col} {b : ℕ} (h : Permitted k F i c b)
    (j : ℕ) (A : Mask) (y : Body) : Certified k (DigitOwner.table k F i c j A y) b := by
  obtain ⟨P,t,hc,hg⟩ := h
  let U := fun x z ↦ marked k i c j A z (fillBits k P c x)
  let V' := fun z x ↦ marked k i c j A (fillWords k P i z) x
  let H := fun u v z x ↦ F (splice k P (U v z) (V' u x),y)
  have he : DigitOwner.table k F i c j A y =
      fun z x ↦ H (encodeWords k P i z) (encodeBits k P c x) z x := by
    funext z x
    simp only [H,U,V',split_marked]
    rfl
  rw [he]
  exact labels k _ _ H (overlap_card k P i c).le hc
    (fun u v ↦ (hg y).pull (U v) (V' u))

theorem at_row {F : Fun} {i : Pos} {c : Col} {b : ℕ} (h : Permitted k F i c b)
    (j : ℕ) : DigitOwner.AtRow k F i c j ((2:ℝ)^b) :=
  fun y A v ↦ certified k (witness k h j A y) v

def All (F : Fun) (b : ℕ) :=
  ∀ (i : Pos) (u : Fin (N+1)) (d : Level), Permitted k F i (levelRow k (i,u) d) b

theorem all_fit {F : Fun} {b : ℕ} (h : All k F b) : DigitOwner.Fits k F b :=
  fun i u d j _ _ ↦ .inr (at_row k (h i u d) j)

theorem finite (χ : ProbComp R) (f : ViewObserver k) {b : ℕ} (hb : b + 2*k ≤ N)
    (h : All k (out k f) b) :
    advantage (native k) N (publicSamples k) χ f ≤ DigitSlice.residual k :=
  DigitOwner.bound k χ f hb (all_fit k h)

def Across (F : Fun) (T : Finset (Fin N)) (b : ℕ) :=
  ∀ i ∈ T, ∀ r ∈ T, i ≠ r → ∀ d : Level,
    let c := levelRow k (i,r.succ) d
    Permitted k F i c b ∨ Permitted k F r c b

theorem interior {F : Fun} {T : Finset (Fin N)} {b : ℕ} (h : Across k F T b) :
    DigitBlock.Fits k T F b := by
  intro c j _ ht
  obtain ⟨i,r,d,rfl,hi,hr,hir,_,ha⟩ := DigitBlock.location k T ht
  right
  rcases h i hi r hr hir d with hl|hu
  · exact ⟨i,fun s hs ↦ (ha s hs).1,at_row k hl j⟩
  exact ⟨r,fun s hs ↦ (ha s hs).2,at_row k hu j⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitOrder
