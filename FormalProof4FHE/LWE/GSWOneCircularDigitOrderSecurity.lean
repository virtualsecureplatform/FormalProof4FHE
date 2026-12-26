import FormalProof4FHE.LWE.GSWOneCircularDigitOrderMasks

/-! # Circular security for adaptive comparisons -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.DigitOrder

open Security GSWSelfKey Prediction GSWSampling GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open DigitSlice (Noises Observers Secure)

/-! ## Adaptive comparisons of sums of arbitrary local real scores -/

section

variable {I U B : Type} [Fintype I] (read : B → I → U)

/-- A node thresholds the sum of arbitrary real scores of the individual
entries. The score functions and the threshold may change after each
answer. The entries can themselves be whole rows or whole columns. -/
inductive Aggregate : ℕ → (B → ℝ) → Prop
  | leaf (z : ℝ) (hz : |z| ≤ 1) : Aggregate 0 (fun _ ↦ z)
  | test {t F G} (a : ℝ) (w : I → U → ℝ) (l : Aggregate t F) (r : Aggregate t G) :
      Aggregate (t+1) (fun x ↦ if ∑ i, w i (read x i) ≤ a then F x else G x)
  | mix {t} {J : Type} [Fintype J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
      (F : J → B → ℝ) (h : ∀ j, Aggregate t (F j)) :
      Aggregate t (fun x ↦ ∑ j, p j * F j x)
  | weaken {a b F} (h : Aggregate a F) (hb : a ≤ b) : Aggregate b F

theorem separated {F : B → ℝ} {t : ℕ} (h : Aggregate read t F)
    (join : B → B → B) (side : I → Bool)
    (he : ∀ x y i, read (join x y) i = if side i then read x i else read y i) :
    Tree B B t (fun x y ↦ F (join x y)) := by
  induction h with
  | leaf z hz =>
    simpa only [mul_one] using Tree.leaf (fun _ : B ↦ z) (fun _ : B ↦ 1)
      (fun _ ↦ hz) (by simp)
  | test a w _ _ il ir =>
    let L (x : B) := ∑ i, if side i then w i (read x i) else 0
    let R (y : B) := ∑ i, if side i then 0 else w i (read y i)
    have hs (x y) : (∑ i, w i (read (join x y) i)) ≤ a ↔ L x ≤ a - R y := by
      rw [le_sub_iff_add_le]
      unfold L R
      rw [← Finset.sum_add_distrib]
      refine iff_of_eq (congrArg (fun z : ℝ ↦ z ≤ a) ?_)
      exact Finset.sum_congr rfl fun i _ ↦ by cases ht : side i <;> simp [he,ht]
    simp_rw [hs]
    exact .compare L (fun y ↦ a-R y) il ir
  | mix p hp hs F _ ih => exact .mix p hp hs (fun j x y ↦ F j (join x y)) ih
  | weaken _ hb ih => exact .weaken ih hb

end

/-! ## Aggregating scores on entire mask rows or columns -/

section

theorem Tree.transpose {Z X : Type} {G : Z → X → ℝ} {t : ℕ} (h : Tree Z X t G) :
    Tree X Z t (fun x z ↦ G z x) := by
  induction h with
  | leaf u v hu hv => simpa only [mul_comm] using Tree.leaf v u hv hu
  | compare u v _ _ il ir =>
    simpa only [neg_le_neg_iff] using Tree.compare (fun x ↦ -v x) (fun z ↦ -u z) il ir
  | mix p hp hs F _ ih => exact .mix p hp hs _ ih
  | weaken _ h ih => exact .weaken ih h

open IntervalBits (out)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open DigitSlice (maskAt)

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "Pos" => Fin (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

open NativeFixedBody (patch)

def byRow (A : Mask) (i : Pos) : Body := A i
def byCol (A : Mask) (c : Col) : V := fun i ↦ A i c

def Rows (F : Fun) (t : ℕ) :=
  ∀ y : Body, Aggregate (byRow k) t (fun A ↦ F (A,y))

def Columns (F : Fun) (t : ℕ) :=
  ∀ y : Body, Aggregate (byCol k) t (fun A ↦ F (A,y))

theorem rows {t : ℕ} {F : Fun} (h : Rows k F t) : All k F (1 + charge k t) := by
  intro i u d
  let P := fun (r : Pos) (_ : Col) ↦ decide (r = i)
  refine ⟨P,t,?_,?_⟩
  · let c : Col := levelRow k (i,u) d
    have hu : bitsAt k P c = {i} := by ext; simp [bitsAt,P]
    change overlap k P i c + _ ≤ _
    rw [overlap,hu]
    simp [wordsAt,P]
  intro y
  refine separated _ (h y) (splice k P) (fun r ↦ decide (r = i)) ?_
  intro A B r
  funext j
  by_cases hr : r = i <;> simp [P,byRow,splice,hr]

theorem columns {t : ℕ} {F : Fun} (h : Columns k F t) : All k F (W + charge k t) := by
  intro i u d
  let c : Col := levelRow k (i,u) d
  let P := fun (_ : Pos) (j : Col) ↦ decide (j ≠ c)
  refine ⟨P,t,?_,?_⟩
  · change overlap k P i c + _ ≤ _
    have hu : wordsAt k P i = {c} := by ext; simp [wordsAt,P]
    rw [overlap,hu]
    simp [bitsAt,P]
  intro y
  refine separated _ (h y) (splice k P) (fun j ↦ decide (j ≠ c)) ?_
  intro A B j
  funext r
  by_cases hj : j = c <;> simp [P,byCol,splice,hj]

/-- Both parties have all responses. A real comparison between arbitrary
functions of two separate groups of rows is enough at each step. -/
def grouped (T : Finset (Fin N)) (F : Fun) (t : ℕ) :=
  Split k F (fun r _ ↦ decide (r ∈ T)) t

theorem groups {T : Finset (Fin N)} {F : Fun} {t a : ℕ}
    (h : grouped k T F t) (ht : T.card ≤ a) (hc : Tᶜ.card ≤ a) :
    All k F (a + charge k t) := by
  intro i u d
  by_cases hi : i ∈ T
  · refine ⟨fun r _ ↦ decide (r ∈ T),t,?_,h⟩
    simpa [overlap,wordsAt,bitsAt,hi] using ht
  refine ⟨fun r _ ↦ decide (r ∈ Tᶜ),t,?_,?_⟩
  · have hi' : i ∈ Tᶜ := Finset.mem_compl.mpr hi
    have he : Finset.univ.filter (fun r ↦ r ∈ Tᶜ) = Tᶜ := by ext; simp
    simp only [overlap,wordsAt,bitsAt,decide_eq_true_eq,he,hi',decide_true]
    simpa using hc
  intro y
  have he (A B : Mask) : splice k (fun r _ ↦ decide (r ∈ Tᶜ)) A B =
      splice k (fun r _ ↦ decide (r ∈ T)) B A := by
    ext r j
    by_cases hr : r ∈ T <;> simp [splice,hr]
  simp_rw [he]
  exact (h y).transpose

end

/-! ## Room for any fixed multiple of the fourth power of the parameter -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem log_room (c : ℕ) :
    ∀ᶠ i in atTop, logWidth (dimension i*2+4) * (4*c) < i := by
  let p : Polynomial ℕ := (2*((size*2+4)+1))^(4*c)
  filter_upwards [eventually_small (scaled p DiscreteGaussianTail.half_pow_negligible)]
    with i hi
  have ht : p.eval i < 2^i := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)] at hi
    exact_mod_cast hi
  have hh (s : ℕ) : 2^logWidth s ≤ 2*(s+1) := by
    rw [logWidth,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  refine (Nat.pow_le_pow_left (hh _) _).trans_lt ?_
  simpa only [p,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_ofNat,Polynomial.eval_one,size_eq] using ht

theorem room (c : ℕ) :
    ∀ᶠ i in atTop, (i+1)^5 + charge i (c*(i+1)^4) + 2*i ≤ dimension i := by
  filter_upwards [log_room c] with i hi
  have hl : 2*charge i (c*(i+1)^4) ≤ (i+1)^5 := by
    rw [charge]
    calc
      _ = (logWidth (dimension i*2+4) * (4*c)) * (i+1)^4 := by ring
      _ ≤ (i+1)*(i+1)^4 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_succ' _ _).symm
  have hu : 4*i ≤ (i+1)^5 := by
    refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos i) (by decide : 2 ≤ 5))
    nlinarith [sq_nonneg ((i:ℤ)-1)]
  change _ ≤ 2*(i+1)^5*1
  omega

theorem charge_mono {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    charge k a ≤ charge k b :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

theorem sufficient (c : ℕ) :
    ∀ᶠ i in atTop, ∀ a t : ℕ, a ≤ (i+1)^5 → t ≤ c*(i+1)^4 →
      a + charge i t + 2*i ≤ dimension i := by
  filter_upwards [room c] with i hi
  intro a t ha ht
  exact (Nat.add_le_add_right (Nat.add_le_add ha (charge_mono ht i)) _).trans hi

end

/-! ## Security for adaptive comparisons of mask data -/

section

open IntervalBits (out)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open DigitSlice (maskAt)

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

theorem all_responses {t : ℕ} {F : Fun} (h : Tree (Body) (Mask) t (fun y A ↦ F (A,y))) :
    DigitOwner.Fits k F (charge k t) := by
  intro i u d j _ _
  left
  intro A y
  let c : Col := levelRow k (i,u) d
  exact energy k (h.pull id
    (fun x : Ks ↦ A + maskAt k c ((2:R)^j • (binaryEmbed x : V)))) y

theorem response (χ : Noises) (f : Observers) (c : ℕ)
    (h : ∀ᶠ i in atTop, ∃ t, t ≤ c*(i+1)^4 ∧
      Tree (Correction.Affine.Body i) (PlantedMasks.Mask i) t
        (fun y A ↦ out i (f i) (A,y))) : Secure χ f := by
  apply DigitOwner.family
  filter_upwards [h,sufficient c] with i hi hs
  obtain ⟨t,ht,hg⟩ := hi
  have he := hs 0 t (Nat.zero_le _) ht
  rw [zero_add] at he
  exact ⟨_,he,all_responses i hg⟩

theorem whole (χ : Noises) (f : Observers)
    (h : ∀ᶠ i in atTop, ∃ b, b + 2*i ≤ dimension i ∧ All i (out i (f i)) b) :
    Secure χ f := by
  apply DigitOwner.family
  filter_upwards [h] with i hi
  obtain ⟨b,hb,ht⟩ := hi
  exact ⟨b,hb,all_fit i ht⟩

theorem aggregate (χ : Noises) (f : Observers) (c : ℕ)
    (h : ∀ᶠ i in atTop, ∃ t, t ≤ c*(i+1)^4 ∧
      (Rows i (out i (f i)) t ∨ Columns i (out i (f i)) t)) : Secure χ f := by
  apply whole
  filter_upwards [h,sufficient c] with i hi hs
  obtain ⟨t,ht,hr|hc⟩ := hi
  · exact ⟨_,hs 1 t (Nat.succ_le_of_lt (by positivity)) ht,rows i hr⟩
  exact ⟨_,hs (width i) t (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 5)) ht,
    columns i hc⟩

theorem two_groups (χ : Noises) (f : Observers) (c : ℕ)
    (h : ∀ᶠ i in atTop, ∃ (T : Finset (Fin (dimension i))) (t : ℕ),
      T.card ≤ (i+1)^5 ∧ Tᶜ.card ≤ (i+1)^5 ∧ t ≤ c*(i+1)^4 ∧
      grouped i T (out i (f i)) t) : Secure χ f := by
  apply whole
  filter_upwards [h,sufficient c] with i hi hs
  obtain ⟨T,t,hT,hC,ht,hg⟩ := hi
  exact ⟨_,hs _ _ le_rfl ht,groups i hg hT hC⟩

def Inside (D : ℕ → ℕ) (f : Observers) :=
  ∀ᶠ i in atTop, ∃ (T : Finset (Fin (dimension i))) (b : ℕ),
    D i ≤ T.card ∧ b + 2*i ≤ dimension i ∧ Across i (out i (f i)) T b

theorem parts (D : ℕ → ℕ) (P : Polynomial ℕ) (f : Observers) (hf : Small f P)
    (h : Inside D f) : DigitBlock.Parts D f := by
  apply DigitBlock.one D P f hf
  filter_upwards [h] with i hi
  obtain ⟨T,b,ht,hb,hp⟩ := hi
  exact ⟨T,b,ht,hb,interior i hp⟩

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (f : Observers)
    (hf : Small f P) (h : Inside (fun i ↦ dimension (atRoot i)) f) : Secure fresh f :=
  DigitBlock.original hl f (parts _ P f hf h)

theorem interval (hl : Hard dimension) :
    ∃ D : ℕ → ℕ, IntervalDepth.Valid D ∧
      ∀ (P : Polynomial ℕ) (f : Observers), Small f P → Inside D f →
        Secure IntervalCover.noise f := by
  obtain ⟨D,hD,hs⟩ := DigitBlock.interval hl
  exact ⟨D,hD,fun P f hf h ↦ hs f (parts D P f hf h)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitOrder
