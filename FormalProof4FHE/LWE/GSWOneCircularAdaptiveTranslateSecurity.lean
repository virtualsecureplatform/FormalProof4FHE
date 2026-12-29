import FormalProof4FHE.LWE.GSWOneCircularColumnVarianceSecurity

/-! # Joint response translations chosen from data preserved by exact refreshes -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveTranslate
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table signals)

open FirstParity (given)
open FirstSample (gap)
open TableParity (Tags)

open NativePublic (offset bump)

open FirstSample (put)
open Sketch (accept)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open TaggedExact (erase)

open ExtraCircuit (joint)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open TableMoment (mean)

open ColumnVariance (clean free delta)

/-! ## A test chosen using data preserved by the refresh -/

section

variable {k d n p u B r : ℕ}
local notation "Ks" => Bits d
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s

variable (T : Finset (Fin n)) (c : Fin n)

variable (h : ZMod (modulus k))
local notation "byKey" s:arg a:arg => (h • put c (0 : BatchTranscript (ZMod (modulus k)) d n)
  a (binaryEmbed s ⬝ᵥ a))

variable {L : Type} [Fintype L]
local notation "Switch" => Bits d → BatchTranscript (ZMod (modulus k)) d n → L
local notation "tests" => L → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "jointDev" F:arg => ColumnVariance.deviation χ Z c h F

def Invariant (t : Switch) :=
  ∀ s X (a : V), t s (X+byKey s a) = t s X

noncomputable def chosen (t : Switch) (F : tests) (s : Ks) :=
  expectation (atKey s) fun X ↦ accept (F (t s X) X)

omit [Fintype L] in
theorem refresh {t : Switch} (ht : Invariant c h t) (F : tests) (s : Ks) :
    chosen χ Z t F s = expectation (atKey s) (fun X ↦ clean c h s (F (t s X)) X) := by
  unfold chosen
  rw [← ColumnVariance.orbit χ Z c h s (fun X ↦ accept (F (t s X) X))]
  simp only [ht _ _ _,clean]

theorem charge (t : Switch) (F : tests) :
    (𝔼 s, expectation (atKey s) (fun X ↦ |delta c h s (F (t s X)) X|)) ≤
      ∑ l : L, jointDev (F l) := by
  unfold ColumnVariance.deviation
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  unfold expectation
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun X _ ↦ ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i ↦ |delta c h s (F i) X|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (t s X))) ENNReal.toReal_nonneg

theorem remove {t : Switch} (ht : Invariant c h t) (F : tests) {δ : ℝ}
    (hd : ∀ l, jointDev (F l) ≤ δ) :
    (𝔼 s, |chosen χ Z t F s - expectation (atKey s) (fun X ↦ free c h (F (t s X)) X)|) ≤
      (Fintype.card L:ℝ)*δ := by
  simp only [refresh χ Z c h ht]
  refine (Finset.expect_le_expect fun _ _ ↦ NativeAux.abs_average _ _ _).trans ?_
  refine (charge χ Z c h t F).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ hd l)

theorem compare {t : Switch} (ht : Invariant c h t) (F G : tests) {δ : ℝ}
    (hf : ∀ l, jointDev (F l) ≤ δ) (hg : ∀ l, jointDev (G l) ≤ δ)
    (he : ∀ l X, free c h (F l) X = free c h (G l) X) :
    (𝔼 s, |chosen χ Z t F s - chosen χ Z t G s|) ≤ 2 * (Fintype.card L:ℝ) * δ := by
  refine (Finset.expect_le_expect fun s _ ↦ abs_sub_le _
    (expectation (atKey s) (fun X ↦ free c h (F (t s X)) X)) _).trans ?_
  rw [Finset.expect_add_distrib,mul_assoc,two_mul]
  refine add_le_add (remove χ Z c h ht F hf) ?_
  simp only [he]
  simp_rw [abs_sub_comm _ (chosen χ Z t G _)]
  exact remove χ Z c h ht G hg

end

/-! ## A joint selection of response offsets on a set of columns -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "price" => FirstMask.price d n (width k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s
local notation "SetC" => Finset (Fin n)
variable (T : Finset (Fin n)) (c : Fin n)
local notation "step" l:arg => (2:ZMod (modulus k))^l

variable (h : ZMod (modulus k))
local notation "step" a:arg y:arg => (h • put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y)

variable {L : Type} [Fintype L]
local notation "Switch" => Bits d → BatchTranscript (ZMod (modulus k)) d n → L
local notation "tests" => L → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

def offset (T : SetC) (v : Ys) : Tr :=
  (0,fun j ↦ if j ∈ T then h * v j else 0)

theorem bump_eq (z : R) : step 0 z = (bump c (h*z) : Tr) := by
  refine Prod.ext ?_ ?_
  · ext i j
    by_cases e : j = c <;> simp [put,bump,e]
  funext j
  by_cases e : j = c <;> simp [put,bump,e]

theorem add_one (T : SetC) (v : Ys) (hc : c ∉ T) :
    offset (d := d) h (insert c T) v = bump c (h * v c) + offset h T v := by
  refine Prod.ext (by simp [offset,bump]) ?_
  funext j
  by_cases e : j = c <;> simp [offset,bump,hc,e]

def reader (T : SetC) (v : L → Ys) (F : Test) : tests :=
  fun l X ↦ F (X + offset h T (v l))

omit [Fintype L] in
theorem erase (T : SetC) (v : L → Ys) (hc : c ∉ T) (F : Test) (l : L) (X : Tr) :
    free c h (reader h (insert c T) v F l) X = free c h (reader h T v F l) X := by
  refine Eq.trans ?_ (ColumnVariance.free_shift c h (reader h T v F l) X 0 (v l c))
  simp only [free,reader,add_one c h T _ hc,bump_eq]
  refine Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
  exact congrArg (fun Y ↦ accept (F Y)) (by abel)

theorem many {a : ℕ} {δ : ℝ} (T : SetC) (t : Switch)
    (ht : ∀ c ∈ T, Invariant c h t) (v : L → Ys)
    (hp : ∀ c ∈ T, ∀ G : Test, Mixture S G (price+a) → ColumnVariance.deviation χ Z c h G ≤ δ)
    (F : Test) (hf : Mixture S F a) :
    (𝔼 s, |chosen χ Z t (reader h T v F) s - score (atKey s) F|) ≤
      T.card * (2 * (Fintype.card L:ℝ) * δ) := by
  induction T using Finset.induction_on with
  | empty =>
    have he (l : L) : reader h ∅ v F l = F := by
      funext X
      have h0 : (offset h ∅ (v l) : Tr) = 0 := by
        simp [offset]
        rfl
      rw [reader,h0,add_zero]
    have hm (s : Ks) : chosen χ Z t (reader h ∅ v F) s = score (atKey s) F := by
      simp only [chosen,he,score,PartialSearch.event,Sketch.accept]
    simp [hm]
  | @insert j U hj ih =>
    have hm (T' : SetC) (l : L) : ColumnVariance.deviation χ Z j h (reader h T' v F l) ≤ δ :=
      hp j (Finset.mem_insert_self _ _) _ (ResponsePad.insert_cost _ hf)
    refine (Finset.expect_le_expect fun s _ ↦ abs_sub_le _ (chosen χ Z t (reader h U v F) s) _).trans ?_
    rw [Finset.expect_add_distrib,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm ((U.card:ℝ)*_)]
    exact add_le_add
      (compare _ _ j h (ht j (Finset.mem_insert_self _ _)) _ _ (hm _) (hm _) (erase j h U v hj F))
      (ih (fun l hl ↦ ht l (Finset.mem_insert_of_mem hl))
        (fun l hl ↦ hp l (Finset.mem_insert_of_mem hl)))

end

/-! ## Translating selected columns after seeing the remaining data -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "price" => FirstMask.price d n (width k)
local notation "Col" => Fin n

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s
local notation "SetC" => Finset (Fin n)
variable (T : Finset (Fin n)) (c : Fin n)
local notation "raw" s:arg => given χ (0 : Bits d → Fin n → ZMod (modulus k)) s

variable (h : ZMod (modulus k))

variable {L : Type} [Fintype L]

def Realizes (F : Test) (b : ℕ) :=
  ∃ (T : SetC) (h : R) (L : Type) (_ : Fintype L), Fintype.card L ≤ b ∧
    ∃ (t : Ks → Tr → L) (v : L → Ys), (∀ i ∈ T, Invariant i h t) ∧
      ∀ s X, accept (F (X + (0,Z s))) = accept (F (X + offset h T (v (t s X))))

noncomputable def gap (F : Test) :=
  𝔼 s, |score (atKey s) F - score (raw s) F|

theorem finite {a b : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (hp : ∀ (c : Col) (h : R) (G : Test), Mixture S G (price+a) →
      ColumnVariance.deviation χ 0 c h G ≤ δ)
    (F : Test) (hf : Mixture S F a) (hr : Realizes Z F b) :
    gap χ Z F ≤ (n:ℝ) * (2*b*δ) := by
  obtain ⟨T,v₀,L',_,hb,t,v,ht,he⟩ := hr
  have hx (s : Ks) : score (atKey s) F = chosen χ 0 t (reader v₀ T v F) s := by
    rw [ProjectedTags.at_key]
    simp only [score,PartialSearch.event,chosen]
    exact congrArg (expectation (raw s)) (funext fun X ↦ he s X)
  unfold gap
  simp only [hx]
  refine (many χ 0 v₀ T t ht v (fun c _ ↦ hp c v₀) F hf).trans ?_
  have hn : T.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ T
  gcongr

end

/-! ## Privacy for a polynomial range of choices invariant under exact shifts -/

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "prodTags" => IntervalOrdinary.correction
local notation "Test" i:arg => Table i → ProbComp Bool

theorem secure (hl : regular) (Z : Tags) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ F : Test i, Mixture (signals i) F (P.eval i) →
        Realizes (Z i) F (Q.eval i) → gap (χ i) (Z i) F ≤ δ i := by
  obtain ⟨δ,hd,hs⟩ := ColumnVariance.ordinary hl (FirstMask.budget P)
  refine ⟨_,scaled (size^2) (scaled (2*Q) hd),?_⟩
  filter_upwards [hs] with i hi
  have h0 := hi.1
  refine ⟨by positivity,fun F hf hr ↦ ?_⟩
  refine (finite _ _ h0 (fun c h G hg ↦ hi.2 c h G
    (TableMoment.grow hg (CleanSample.budget_bound i P))) F hf hr).trans ?_
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,size_eq,
    Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ExtraPrivacy.count i) (by positivity)

theorem conditional (hl : regular) (Z : Tags) (P Q : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : ∀ i, Mixture (signals i) (F i) (P.eval i))
    (hr : ∀ᶠ i in atTop, Realizes (Z i) (F i) (Q.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (mean (χ i) (Z i) (F i))) := by
  obtain ⟨δ,hd,hs⟩ := secure hl Z P Q
  have hg := (TableMoment.private_iff 0).mp (TableParity.ordinary hl) P F hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hd hg)
  filter_upwards [hs,hr] with i hi he
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (add_le_add (hi.2 _ (hf i) he) le_rfl)
  unfold TableMoment.mean gap
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ abs_sub_le _ _ _

theorem stored (hl : regular) (P Q : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hr : ∀ᶠ i in atTop, Realizes (prodTags i) (IntervalTriangle.observer i (F i)) (Q.eval i)) :
    DigitSlice.Secure IntervalCover.noise F := by
  apply (IntervalTriangle.comparison hl P F hf).mpr
  refine negligible_of_le ?_ (conditional hl prodTags (NativeTriangle.budget P) Q
    (fun i ↦ IntervalTriangle.observer i (F i)) (fun i ↦ IntervalTriangle.efficient i P _ (hf i)) hr)
  exact fun _ ↦ ENNReal.ofReal_le_ofReal (TableMoment.marginal _ _ _)

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveTranslate
