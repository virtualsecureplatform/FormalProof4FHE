import FormalProof4FHE.LWE.GSWOneCircularShiftCoverList

/-! # A single list of high shifts covers arbitrary choices of overlapping sums -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShiftCover
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux rounds)
open IntervalTriangle (Table signals)

open Sketch (accept)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open ExactFamily (limit)

open LabelledHash (Coins)

open SampleHash (coefficients body)

open TableMoment (mean)

open ResponsePad (height)

open AdaptiveTranslate (Invariant Realizes)

/-! ## Matching the full vector of product shifts on each preserved view -/

section

variable (k : ℕ)
local notation "j₀" => FreeSet.index k
local notation "w" => width (FreeSet.index k)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "Ks" => Bits (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Z" => IntervalOrdinary.correction k
local notation "H" => ResponsePad.height k
local notation "Test" => Table k → ProbComp Bool
local notation "B" => Box (Nat.choose (aux k) 2) 1
local notation "all" => (Finset.univ : Finset (Fin (Nat.choose (aux k) 2)))
local notation "trials" => aux k + width (FreeSet.index k) * (Nat.choose (aux k) 2) * (aux k) +
  width (FreeSet.index k) * (Nat.choose (aux k) 2) + 1

theorem binary (s : Ks) :
    ∃ z : Col → ℕ, (∀ i, z i ≤ 1) ∧ Z s = H • (-(fun i ↦ (z i:R))) := by
  have h (c : Col) : ∃ t : ℕ, t ≤ 1 ∧ Z s c = H * -(t:R) := by
    have ht : Z s c = 0 ∨ Z s c = -H := by
      obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers c
      cases hx : s x <;> cases hy : s y <;>
        simp [IntervalOrdinary.entry,height,binaryEmbed,hx,hy]
    rcases ht with e|e
    · exact ⟨0,by decide,by simp [e]⟩
    exact ⟨1,le_rfl,by simp [e]⟩
  choose z hz he using h
  exact ⟨z,hz,funext he⟩

theorem count : Fintype.card (Ks × Tr) < 2^trials := by
  rw [Fintype.card_prod,show Fintype.card Ks = 2^d by simp [Bits]]
  change 2^d * Fintype.card (As × (Ys)) < _
  rw [Fintype.card_prod]
  have hm : Fintype.card As = ((2^w)^n)^d := by
    change Fintype.card (Fin d → Fin n → R) = _
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card]
    unfold modulus
    rfl
  rw [hm,Fintype.card_fun,Fintype.card_fin,ZMod.card,show modulus j₀ = 2^w by unfold modulus; rfl]
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  omega

def Compressed (F : Test) (L : Type) :=
  ∃ g : Ks → Tr → Table k, (∀ c, Invariant c H g) ∧
    ∀ s Y, ∃ f : B → L, ∀ x y, f x = f y → ∀ X, g s X = Y →
      accept (F (X+(0,Z s))) =
        accept (F (X+(0,Z s + H • (castWord y - castWord x : Ys))))

theorem realizes {L : Type} [Fintype L] {F : Test} (hf : Compressed k F L) :
    Realizes Z F ((2 * Fintype.card L)^2 * trials) := by
  obtain ⟨g,hg,hf⟩ := hf
  let p : Ks × Tr → (Ys) → Prop := fun e v ↦ ∀ X, g e.1 X = e.2 →
    accept (F (X+(0,Z e.1))) = accept (F (X+(0,H • v)))
  have ht (e : Ks × Tr) : Expresses 1 L (p e) := by
    obtain ⟨z,hz,he⟩ := binary k e.1
    obtain ⟨f,hh⟩ := hf e.1 e.2
    refine ⟨z,hz,f,fun x y h X hx ↦ ?_⟩
    refine (hh x y h X hx).trans ?_
    rw [he,smul_sub H (castWord y - castWord x) (fun i ↦ (z i:R)),smul_neg,
      sub_eq_add_neg (H • _),add_comm (-(H • _))]
  obtain ⟨v,hv⟩ := simultaneous (by decide : 0 < 1) (count k) p ht
  choose t ht using hv
  refine ⟨all,H,Fin ((2 * Fintype.card L)^2 * trials),inferInstance,(Fintype.card_fin _).le,
    fun s X ↦ t (s,g s X),v,?_,?_⟩
  · intro c _ s X a
    simp only [hg c s X a]
  intro s X
  simp only [AdaptiveTranslate.offset,Finset.mem_univ,ite_true]
  exact ht (s,g s X) X rfl

end

/-! ## Arbitrary overlapping subsets selected after seeing every low bit -/

section

variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Words" => Coins (Nat.choose (aux k) 2) 1
local notation "Test" => Table k → ProbComp Bool
local notation "Family" r:arg => Table k → Fin r → Coins (Nat.choose (aux k) 2) 1
variable {r : ℕ}
local notation "B" => Box (Nat.choose (aux k) 2) 1
local notation "all" => (Finset.univ : Finset (Fin (Nat.choose (aux k) 2)))
local notation "Answers" => Fin r → Fin (((Nat.choose (aux k) 2)+1)^3)

theorem labels (x : Words) :
    ∃ f : B → Fin ((n+1)^3), ∀ y, body (castWord y : Ys) x = ((f y).val:R) := by
  have h (y : B) : (∑ i, (y i).val * (x i).val) < (n+1)^3 := by
    have hb (i : Col) : (y i).val * (x i).val ≤ 2*n+1 := by
      have hx := (x i).isLt
      simpa using Nat.mul_le_mul (y i).isLt.le (show (x i).val ≤ 1 by omega)
    have hs : (∑ i, (y i).val * (x i).val) ≤ n * (2*n+1) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hb i)
    exact lt_of_le_of_lt hs (by nlinarith [Nat.zero_le (n^3)])
  refine ⟨fun y ↦ ⟨_,h y⟩,fun y ↦ ?_⟩
  simp only [body,dotProduct,castWord,coefficients,Nat.cast_sum,Nat.cast_mul]

theorem sums {get : Family r} {F : Test}
    (hr : AdaptiveSums.Reads k all get F) : Compressed k F Answers := by
  refine ⟨fun _ ↦ AdaptiveSums.base k all,?_,?_⟩
  · intro c s X a
    exact AdaptiveSums.shift k all c (Finset.mem_univ _) X a _
  intro s Y
  choose f hf using fun j ↦ labels k (get Y j)
  refine ⟨fun x j ↦ f j x,?_⟩
  intro x y h X hx
  change AdaptiveSums.base k all X = Y at hx
  refine hr _ _ (by simp) ?_ ?_
  · intro c
    simp only [Prod.snd_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,← mul_assoc,
      IncidentTags.vanishes,zero_mul,add_zero]
  intro j
  rw [AdaptiveSums.base_eq k all _ _ (IncidentTags.low k s),hx]
  have hg : body (castWord y : Ys) (get Y j) = body (castWord x : Ys) (get Y j) := by
    rw [hf,hf,show f j x = f j y from congrFun h j]
  unfold body at hg ⊢
  simp only [Prod.snd_add,add_dotProduct,smul_dotProduct,sub_dotProduct,hg,sub_self,smul_zero,
    add_zero]

end

/-! ## Security of growing families of arbitrarily overlapping sums -/

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "w" i:arg => width (FreeSet.index i)
local notation "n" i:arg => Nat.choose (aux i) 2
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "prodTags" => IntervalOrdinary.correction
local notation "Test" i:arg => Table i → ProbComp Bool
local notation "Z" i:arg => IntervalOrdinary.correction i
local notation "cost" b:arg => (((Polynomial.X+1:Polynomial ℕ)^(2*b))^3)

noncomputable def price (Q : Polynomial ℕ) :=
  (2*Q)^2 * (size + (Polynomial.X+1)^2 * size^2 * size + (Polynomial.X+1)^2 * size^2 + 1)

def ShortCode (i : ℕ) (F : Test i) (a : ℕ) :=
  ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ a ∧ Compressed i F L

theorem charge {i : ℕ} {F : Test i} {Q : Polynomial ℕ} (hf : ShortCode i F (Q.eval i)) :
    Realizes (Z i) F ((price Q).eval i) := by
  obtain ⟨L,_,hl,hc⟩ := hf
  obtain ⟨W,u,D,hD,hd,he⟩ := realizes i hc
  refine ⟨W,u,D,hD,hd.trans ?_,he⟩
  simp only [price,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,size_eq]
  have hs := ExtraPrivacy.count i
  have hw : w i ≤ (i+1)^2 := (IntervalTriangle.widths i).2.2
  have ht := IntervalTriangle.room i
  gcongr

theorem secure (hl : regular) (P Q : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : ∀ i, Mixture (signals i) (F i) (P.eval i))
    (hv : ∀ᶠ i in atTop, ShortCode i (F i) (Q.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (mean (χ i) (Z i) (F i))) := by
  refine AdaptiveTranslate.conditional hl prodTags P (price Q) F hf ?_
  exact hv.mono fun _ hi ↦ charge hi

theorem stored (hl : regular) (P Q : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hv : ∀ᶠ i in atTop, ShortCode i (IntervalTriangle.observer i (F i)) (Q.eval i)) :
    DigitSlice.Secure IntervalCover.noise F := by
  refine AdaptiveTranslate.stored hl P (price Q) F hf ?_
  exact hv.mono fun _ hi ↦ charge hi

def Visible (i b : ℕ) (F : Test i) :=
  ∃ r ≤ limit b i, ∃ get : Table i → Fin r → Coins (n i) 1, AdaptiveSums.Reads i Finset.univ get F

theorem code {i b : ℕ} (hr : 1 ≤ rounds i) {F : Test i} (hv : Visible i b F) :
    ShortCode i F ((cost b).eval i) := by
  obtain ⟨r,ht,get,hg⟩ := hv
  refine ⟨_,inferInstance,?_,sums i hg⟩
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul,mul_comm,pow_mul,
    Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by omega) ht).trans (ErrorHints.paths b i hr)) _

theorem projected (hl : regular) (P : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : ∀ i, Mixture (signals i) (F i) (P.eval i)) (b : ℕ)
    (hv : ∀ᶠ i in atTop, Visible i b (F i)) :
    negligible (fun i ↦ ENNReal.ofReal (mean (χ i) (Z i) (F i))) := by
  refine secure hl P (cost b) F hf ?_
  filter_upwards [hv,FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  exact code hr hi

theorem stored_sums (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) (b : ℕ)
    (hv : ∀ᶠ i in atTop, Visible i b (IntervalTriangle.observer i (F i))) :
    DigitSlice.Secure IntervalCover.noise F := by
  refine stored hl P (cost b) F hf ?_
  filter_upwards [hv,FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  exact code hr hi

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftCover
