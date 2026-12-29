import FormalProof4FHE.LWE.GSWOneCircularIntervalOrdinarySecurity

/-! # Moving both orientations of every chosen product -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairedShift
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativeParity (offset)
open OuterLWE (value)
open IntervalCover (noise)
open IntervalBits (loss)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalDepth (real_law real_signal)

open NativeHints (address address_public address_body address_pair)
open SecretFilter (translated Uniform)

/-! ## One response translation for both orders of a product -/

section

variable (k : ℕ)
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "R" => ZMod (modulus k)
local notation "pair" => Fin (dimension k) × Fin (dimension k)
local notation "sgn" => SparseClique.sign (modulus k)

def order (i j : I) : pair := (min i j,max i j)

def pairs (A : Rows) := (A ×ˢ A).filter fun u ↦ u.1 < u.2

def pulse (i j : I) : Y := fun c ↦
  match address k c with
  | none => 0
  | some (x,y,d) => if order k x y = (i,j) then (2:R)^d.val else 0

def term (s : Ks) (z : pair) : Y :=
  fun c ↦ pulse k z.1 z.2 c * (sgn (s z.1) * sgn (s z.2))

theorem member (A : Rows) (x y : I) :
    order k x y ∈ pairs k A ↔ x ≠ y ∧ x ∈ A ∧ y ∈ A := by
  rcases lt_trichotomy x y with h|rfl|h
  · simp [pairs,order,h.le,h,h.ne]
  · simp [pairs,order]
  simp [pairs,order,h.le,h,h.ne',and_comm]

theorem signs (s : Ks) (x y : I) :
    sgn (s (order k x y).1) * sgn (s (order k x y).2) = sgn (s x) * sgn (s y) := by
  rcases le_total x y with h|h
  · simp [order,min_eq_left h,max_eq_right h]
  simp [order,min_eq_right h,max_eq_left h,mul_comm]

theorem at_pair (s : Ks) (A : Rows) (x y : I) (d : Level) :
    (∑ z ∈ pairs k A, term k s z) (levelRow k (x,y.succ) d) =
      -SparseClique.shift k s A (levelRow k (x,y.succ) d) := by
  erw [Finset.sum_apply,SparseClique.pair]
  simp only [term,pulse,address_pair,Prod.mk.eta,ite_mul,zero_mul]
  simp only [Finset.sum_ite_eq,member,signs]
  split <;> simp

theorem decompose (s : Ks) (A : Rows) :
    ∑ z ∈ pairs k A, term k s z = -SparseClique.shift k s A := by
  funext c
  refine NativePad.columns k (P := fun i ↦
    (∑ z ∈ pairs k A, term k s z) i = (-SparseClique.shift k s A) i) ?_ ?_ c
  · intro i
    simp [Finset.sum_apply,term,pulse,address_public,SparseClique.fixed_public]
  intro x y d
  cases y using Fin.cases with
  | zero =>
    erw [Finset.sum_apply,Pi.neg_apply,SparseClique.fixed_first]
    simp [term,pulse,address_body]
  | succ y => exact at_pair k s A x y d

theorem either (s : Ks) (z : pair) :
    term k s z = pulse k z.1 z.2 ∨ term k s z = -pulse k z.1 z.2 := by
  have hh : sgn (s z.1) * sgn (s z.2) = 1 ∨ sgn (s z.1) * sgn (s z.2) = -1 := by
    cases hx : s z.1 <;> cases hy : s z.2 <;> simp [SparseClique.sign]
  rcases hh with hh|hh
  · left; funext c; rw [term,hh,mul_one]
  right; funext c; rw [term,hh,mul_neg_one,Pi.neg_apply]

end

/-! ## A bound for the signed change on a set of pairs -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Finset (Fin (dimension k))
local notation "µ" => noise k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "m" => FreeSet.amount k
local notation "w" => width (FreeSet.index k)
local notation "pair" => Fin (dimension k) × Fin (dimension k)

def Tests (f : offer) (δ : ℝ) := ∀ (i j : I), i < j → ∀ z : Obs,
  |translated k f z - translated k f (z+(0,pulse k i j))| ≤ δ

theorem add_term {f : offer} {δ : ℝ} (ht : Tests k f δ) (A : Rows) (s : Ks)
    (z : pair) (hz : z ∈ pairs k A) (x : Obs) :
    |translated k f x - translated k f (x+(0,term k s z))| ≤ δ := by
  have hh := ht z.1 z.2 (Finset.mem_filter.mp hz).2
  rcases either k s z with he|he
  · rw [he]; exact hh x
  rw [he,abs_sub_comm]
  have h := hh (x + (0,-pulse k z.1 z.2))
  simpa only [add_assoc,Prod.mk_add_mk,add_zero,neg_add_cancel,Prod.mk_zero_zero] using h

theorem steps {α V' : Type} [AddCommGroup V'] (F : V' → ℝ) (X : α → V')
    (U : Finset α) {δ : ℝ} (hp : ∀ i ∈ U, ∀ y, |F y - F (y + X i)| ≤ δ) :
    |F 0 - F (∑ i ∈ U, X i)| ≤ U.card * δ := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,Finset.sum_insert hi,add_comm (X i)]
    exact (abs_sub_le _ _ _).trans (add_le_add (ih fun j hj ↦ hp j
      (Finset.mem_insert_of_mem hj)) (hp i (Finset.mem_insert_self _ _) _))

open SecretFilter (depends localize signed)
open IntervalFifteen (center offset_center)

theorem steps_at {α U V' : Type} [AddCommGroup U] [AddCommGroup V'] (F : U × V' → ℝ)
    (X : α → V') (T : Finset α) {δ : ℝ}
    (hp : ∀ i ∈ T, ∀ y, |F y - F (y + (0,X i))| ≤ δ) (x : U × V') :
    |F x - F (x + (0,∑ i ∈ T, X i))| ≤ T.card * δ := by
  have hh := steps (fun y ↦ F (x+(0,y))) X T (δ := δ) (fun i hi y ↦ by
    have he : x + (0,y) + (0,X i) = x + (0,y+X i) := by
      apply Prod.ext <;> simp [add_assoc]
    exact he ▸ hp i hi (x+(0,y)))
  simpa only [Prod.mk_zero_zero,add_zero] using hh

theorem sum (f : offer) (A : Rows) {δ : ℝ} (hd : 0 ≤ δ) (ht : Tests k f δ) (s : Ks) :
    Uniform k f (fun _ ↦ -SparseClique.shift k s A)
      ((A.card:ℝ)^2 * W * max δ (loss k w)) := by
  intro x
  rw [SecretFilter.diff]
  rw [← decompose]
  have hh := steps_at (translated k f) (term k s) (pairs k A) (add_term k ht A s) x
  have hu : (pairs k A).card ≤ A.card^2*W := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product,← pow_two]
    exact Nat.le_mul_of_pos_right _ (by unfold width scale; positivity)
  have hx : ((pairs k A).card:ℝ) ≤ (A.card:ℝ)^2*W := by exact_mod_cast hu
  exact hh.trans (mul_le_mul hx (le_max_left δ (loss k w)) hd (by positivity))

theorem comparison (f : offer) {A : Rows} (ha : A.card = m) {δ : ℝ} (hd : 0 ≤ δ)
    (ht : Tests k f δ) :
    |score realView f - 𝔼 s, value k µ f s (center k (FreeSet.move A s))| ≤ SecretFilter.cost k δ := by
  have hh := localize k f A _ (depends k A) (sum k f A hd ht) 0
  rw [ha] at hh
  rw [real_law,← Finset.expect_sub_distrib]
  refine le_trans (le_of_eq ?_) hh
  refine congrArg abs (Finset.expect_congr rfl ?_)
  intro s _
  rw [real_signal,value,NativeParity.offset_run,offset_center,signed]
  unfold SecretFilter.bias IntervalDepth.observe
  simp [offset,sub_eq_add_neg]

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedShift
