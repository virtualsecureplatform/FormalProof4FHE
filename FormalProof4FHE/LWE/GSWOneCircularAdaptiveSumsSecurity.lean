import FormalProof4FHE.LWE.GSWOneCircularAdaptiveTranslateSecurity

/-! # Choosing dense sums and their pivots from a partially visible table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveSums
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

open FirstSample (put)
open Sketch (accept)

open ExactFamily (limit)

open LabelledHash (Coins)

open SampleHash (coefficients body)

open ExtraCircuit (cost)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open TableMoment (mean)

open ResponsePad (height)

open AdaptiveTranslate (Realizes)

/-! ## A common list of translations for variable subset sums -/

section

variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "V" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => Table k
local notation "Ks" => Bits (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Z" => IntervalOrdinary.correction k
local notation "H" => ResponsePad.height k
local notation "attenuate" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k)/3)
local notation "Words" => Coins (Nat.choose (aux k) 2) 1
local notation "SetC" => Finset (Fin (Nat.choose (aux k) 2))
variable {r : ℕ}

theorem values (s : Ks) (x : Words) :
    ∃ a : Fin (n+1), body (Z s) x = H * (-(a.val:R)) := by
  have hc (i : Col) : ∃ a : ℕ, a ≤ 1 ∧ Z s i * coefficients x i = -H * (a:R) := by
    have ht : Z s i = 0 ∨ Z s i = -H := by
      obtain ⟨u,v,h,rfl⟩ := Triangle.covers i
      cases hx : s u <;> cases hy : s v <;>
        simp [IntervalOrdinary.entry,height,binaryEmbed,hx,hy]
    rcases ht with e|e
    · exact ⟨0,Nat.zero_le _,by simp [e]⟩
    exact ⟨(x i).val,by have := (x i).isLt; omega,by simp only [e,coefficients]⟩
  choose a ha he using hc
  have hn : (∑ i, a i) ≤ n := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ ha i)
  refine ⟨⟨_,Nat.lt_succ_of_le hn⟩,?_⟩
  simp only [body,dotProduct,he,Nat.cast_sum,Finset.mul_sum,mul_neg,neg_mul,Finset.sum_neg_distrib]

def base (T : SetC) (X : Tr) : Tr :=
  (Matrix.of fun i j ↦ if j ∈ T then attenuate * X.1 i j else X.1 i j,
    fun c ↦ attenuate * X.2 c)

theorem shift (T : SetC) (c : Col) (hc : c ∈ T) (X : Tr) (a : V) (y : R) :
    base k T (X + H • put c (0 : Tr) a y) = base k T X := by
  refine Prod.ext ?_ ?_
  · ext i j
    by_cases h : j = c
    · subst j
      simp [base,hc,put,mul_add,← mul_assoc,IncidentTags.vanishes]
    simp [base,h,put]
  funext j
  by_cases h : j = c
  · subst j
    simp [base,put,mul_add,← mul_assoc,IncidentTags.vanishes]
  simp [base,h,put]

end

/-! ## Placing the selected offsets at a private position in each sum -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => Table k
local notation "H" => ResponsePad.height k
local notation "attenuate" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k)/3)
local notation "Words" => Coins (Nat.choose (aux k) 2) 1
local notation "Test" => Table k → ProbComp Bool
local notation "Family" r:arg => Table k → Fin r → Coins (Nat.choose (aux k) 2) 1
variable {r : ℕ}

variable (T : Finset (Fin (Nat.choose (aux k) 2))) (p : Fin r ↪ Fin (Nat.choose (aux k) 2))
local notation "Label" => Fin r → Fin (Nat.choose (aux k) 2 + 1)

def vector (l : Label) : Ys := ∑ j, Pi.single (p j) (-((l j).val:R))

theorem place (hp : ∀ j, p j ∈ T) (l : Label) :
    (AdaptiveTranslate.offset H T (vector k p l) : Tr) = (0,H • vector k p l) := by
  refine Prod.ext rfl ?_
  funext c
  by_cases hc : c ∈ T
  · simp [AdaptiveTranslate.offset,hc]
  have he (j : Fin r) : c ≠ p j := fun e ↦ hc (e.symm ▸ hp j)
  simp [AdaptiveTranslate.offset,vector,hc,Finset.sum_apply,Pi.single_eq_of_ne (he _)]

theorem response (j : Fin r) (x : Words) (hp : ∀ i, (x (p i)).val = if i = j then 1 else 0)
    (l : Label) :
    body (H • vector k p l) x = H * (-((l j).val:R)) := by
  rw [body,smul_dotProduct,smul_eq_mul,vector,sum_dotProduct,Finset.sum_eq_single j]
  · simp [single_dotProduct,coefficients,hp]
  · intro i _ hi
    simp [single_dotProduct,coefficients,hp,hi]
  simp

def Reads (get : Family r) (F : Test) :=
  ∀ (X Y : Tr), X.1 = Y.1 → (∀ c, attenuate * X.2 c = attenuate * Y.2 c) →
    (∀ j, body X.2 (get (base k T X) j) = body Y.2 (get (base k T X) j)) →
    accept (F X) = accept (F Y)

theorem base_eq (X : Tr) (v : Ys) (hv : ∀ c, attenuate * v c = 0) :
    base k T (X+(0,v)) = base k T X := by
  simp [base,mul_add,hv]

end

/-! ## A different set of positions for each view -/

section

variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => Table k
local notation "Ks" => Bits (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Z" => IntervalOrdinary.correction k
local notation "H" => ResponsePad.height k
local notation "Test" => Table k → ProbComp Bool
local notation "Family" r:arg => Table k → Fin r → Coins (Nat.choose (aux k) 2) 1
variable {r : ℕ}

variable (T : Finset (Fin (Nat.choose (aux k) 2)))
local notation "Label" => Fin r → Fin (Nat.choose (aux k) 2 + 1)
local notation "Pivots" => Fin r ↪ Fin (Nat.choose (aux k) 2)
local notation "Code" => (Fin r ↪ Fin (Nat.choose (aux k) 2)) ×
  (Fin r → Fin (Nat.choose (aux k) 2 + 1))

def Positions (get : Family r) :=
  ∀ X, ∃ p : Pivots, (∀ j, p j ∈ T) ∧
    ∀ j i, (get X j (p i)).val = if i = j then 1 else 0

theorem realizes {get : Family r} {F : Test}
    (hr : Reads k T get F) (hp : Positions k T get) :
    Realizes Z F (n^r * (n+1)^r) := by
  choose p ha hb using hp
  choose a he using values k
  have hn : Fintype.card Pivots ≤ n^r := by
    have hi : Function.Injective (fun f : Pivots ↦ (f : Fin r → Col)) := by
      intro f g e
      exact Function.Embedding.ext (fun i ↦ congrFun e i)
    simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective _ hi
  have hc : Fintype.card Code ≤ n^r * (n+1)^r := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hn
  let l : Ks → Tr → Label := fun s X j ↦ a s (get X j)
  let t : Ks → Tr → Code := fun s X ↦ (p (base k T X),l s (base k T X))
  let v : Code → Ys := fun b ↦ vector k b.1 b.2
  refine ⟨T,H,Code,inferInstance,hc,t,v,?_,?_⟩
  · intro i hi s X u
    simp only [t,shift k T i hi]
  intro s X
  have ht : ∀ j i, (get (base k T X) j (p (base k T X) i)).val = if i = j then 1 else 0 :=
    hb (base k T X)
  simp only [t,v,place k T _ (ha _)]
  refine hr _ _ (by simp) ?_ ?_
  · intro c
    simp only [Prod.snd_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
      IncidentTags.low,← mul_assoc,IncidentTags.vanishes,zero_mul]
  intro j
  rw [base_eq k T _ _ (IncidentTags.low k s)]
  simp only [Prod.snd_add,body,add_dotProduct]
  exact congrArg (_ + ·) ((he s _).trans (response k _ j _ (ht j) (l s (base k T X))).symm)

end

/-! ## Choosing subset sums after seeing full masks outside the reserved columns -/

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "n" i:arg => Nat.choose (aux i) 2
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "prodTags" => IntervalOrdinary.correction
local notation "Test" i:arg => Table i → ProbComp Bool
local notation "Z" i:arg => IntervalOrdinary.correction i
local notation "square" b:arg => ((Polynomial.X+1:Polynomial ℕ)^(2*b+2*b))

def Visible (i b : ℕ) (F : Test i) :=
  ∃ T, ∃ r ≤ limit b i, ∃ get : Table i → Fin r → Coins (n i) 1,
    Reads i T get F ∧ Positions i T get

theorem cost {i b : ℕ} (hr : 1 ≤ rounds i) {F : Test i} (h : Visible i b F) :
    Realizes (Z i) F ((square b).eval i) := by
  obtain ⟨T,r,ht,get,hg,hp⟩ := h
  obtain ⟨W,u,L,hL,hc,he⟩ := realizes i T hg hp
  refine ⟨W,u,L,hL,hc.trans ?_,he⟩
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,pow_add]
  have hs := (Nat.pow_le_pow_right (by omega) ht).trans (ErrorHints.paths b i hr)
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans hs) hs

theorem secure (hl : regular) (P : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : ∀ i, Mixture (signals i) (F i) (P.eval i)) (b : ℕ)
    (hv : ∀ᶠ i in atTop, Visible i b (F i)) :
    negligible (fun i ↦ ENNReal.ofReal (mean (χ i) (Z i) (F i))) := by
  refine AdaptiveTranslate.conditional hl prodTags P (square b) F hf ?_
  filter_upwards [hv,FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  exact cost hr hi

theorem stored (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) (b : ℕ)
    (hv : ∀ᶠ i in atTop, Visible i b (IntervalTriangle.observer i (F i))) :
    DigitSlice.Secure IntervalCover.noise F := by
  refine AdaptiveTranslate.stored hl P (square b) F hf ?_
  filter_upwards [hv,FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hr
  exact cost hr hi

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveSums
