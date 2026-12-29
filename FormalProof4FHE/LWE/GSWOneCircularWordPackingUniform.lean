import FormalProof4FHE.LWE.GSWOneCircularWordPackingCarry

/-! # Uniformity of an arbitrary selection of distinct digit positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordPacking
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW

/-! ## Packing consecutive digits with a free high word -/

section

variable {q p d L E : ℕ} [NeZero q] [NeZero p]
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {h : ℕ} [NeZero h]
local notation "H" => ZMod h
local notation "Values" => Fin L → ZMod p

def number (x : Values) (c : ℕ) : ℕ := (∑ i, p^i.val * (x i).val) + p^L*c

omit [NeZero p] in
theorem separate (x : Fin (L+1) → P) (c : ℕ) :
    number x c = (x 0).val + p*number (fun j : Fin L ↦ x j.succ) c := by
  rw [number,Fin.sum_univ_succ,number]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_add,
    Finset.mul_sum,add_assoc,mul_assoc]

theorem quotient (x : Fin (L+1) → P) (c : ℕ) :
    number x c / p = number (fun j : Fin L ↦ x j.succ) c := by
  rw [separate,Nat.add_mul_div_left _ _ (NeZero.pos p),
    Nat.div_eq_of_lt (ZMod.val_lt _),zero_add]

theorem tail (x : Values) (c : ℕ) : number x c / p^L = c := by
  induction L with
  | zero => simp [number]
  | succ r ih => rw [pow_succ',← Nat.div_div_eq_div_mul,quotient,ih]

theorem read_number (x : Values) (c : ℕ) (j : Fin L) : ((number x c / p^j.val : ℕ) : P) = x j := by
  induction L with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero,pow_zero,Nat.div_one,separate,Nat.cast_add,Nat.cast_mul]
      simp
    | succ i =>
      rw [Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,quotient]
      exact ih _ i

omit [NeZero q] in
theorem unpack (hp : p^L ∣ q) (x : Values) (c : ℕ) (j : Fin L) :
    digit p j.val (number x c : Q) = x j := by
  rw [natCast ((pow_dvd_pow p j.isLt).trans hp),read_number]

omit [NeZero q] in
theorem fits (hq : q = p^L*h) (x : Values) (c : H) : number x c.val < q := by
  rw [hq,mul_comm,← Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos p) _),tail]
  exact c.val_lt

def combine (q : ℕ) (w : (Values) × H) : ZMod q := ↑(number w.1 w.2.val)

theorem bijective (hq : q = p^L*h) :
    Function.Bijective (combine (p := p) (L := L) (h := h) q) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ hs
    have ha : number x u.val = number y v.val := by
      have hb := congrArg ZMod.val hs
      unfold combine at hb
      rwa [ZMod.val_natCast_of_lt (fits hq x u),ZMod.val_natCast_of_lt (fits hq y v)] at hb
    apply Prod.ext
    · change x = y
      funext j
      rw [← read_number x u.val j,ha,read_number]
    change u = v
    apply ZMod.val_injective
    rw [← tail x u.val,ha,tail]
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,hq]

noncomputable def equiv (hq : q = p^L*h) : ((Values) × H) ≃ Q :=
  Equiv.ofBijective _ (bijective hq)

theorem digits (hq : q = p^L*h) (w : (Values) × H) (j : Fin L) :
    digit p j.val (equiv hq w) = w.1 j :=
  unpack ⟨h,hq⟩ w.1 w.2.val j

end

/-! ## Uniformity of every non-repeating selection of words and digit positions -/

section

variable {I J G : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype G] [Nonempty G]

theorem projected (e : I ↪ J) (F : (I → G) → ℝ) :
    (𝔼 x : J → G, F (x ∘ e)) = 𝔼 y, F y := by
  let W := {j : J // j ∉ Set.range e}
  let u : I ⊕ W ≃ J := (Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl W)).trans (Equiv.sumCompl (· ∈ Set.range e))
  let v := (u.symm.arrowCongr (Equiv.refl G)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have ht := Fintype.expect_equiv v (fun x ↦ F (x ∘ e)) (fun y ↦ F y.1) (fun _ ↦ rfl)
  rw [ht,NativePad.avg_prod]
  simp only [Finset.expect_const Finset.univ_nonempty]

end

section

variable {q p d L E : ℕ} [NeZero q] [NeZero p]
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {h : ℕ} [NeZero h]
local notation "H" => ZMod h

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

noncomputable def blocks (hq : q = p^L*h) :
    ((I × Fin L → P) × (I → H)) ≃ (I → Q) :=
  (Equiv.prodCongr (Equiv.curry I (Fin L) P) (Equiv.refl _)).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ ↦ equiv hq))

omit [Fintype I] [DecidableEq I] in
theorem read (hq : q = p^L*h) (x : (I × Fin L → P) × (I → H)) (i : I) (j : Fin L) :
    digit p j.val (blocks hq x i) = x.1 (i,j) :=
  digits hq (fun t ↦ x.1 (i,t),x.2 i) j

def select (p : ℕ) (e : J ↪ I × Fin L) (x : I → Q) : J → ZMod p :=
  fun i ↦ digit p (e i).2.val (x (e i).1)

theorem uniform (hq : q = p^L*h) (e : J ↪ I × Fin L) (F : (J → P) → ℝ) :
    (𝔼 x : I → Q, F (select p e x)) = 𝔼 y, F y := by
  have ht := Fintype.expect_equiv (blocks (I := I) hq)
    (fun x ↦ F (x.1 ∘ e)) (fun x ↦ F (select p e x)) (fun x ↦ congrArg F
      (funext fun i ↦ (read hq x (e i).1 (e i).2).symm))
  rw [← ht,NativePad.avg_prod]
  simp only [Finset.expect_const Finset.univ_nonempty]
  exact projected e F

def vector (e : J ↪ I × Fin L) : J × Fin d ↪ (I × Fin d) × Fin L where
  toFun v := (((e v.1).1,v.2),(e v.1).2)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective (Prod.ext h.1.1 h.2)) h.1.2

def masks (p : ℕ) (e : J ↪ I × Fin L) (A : I → Fin d → Q) : J → Fin d → ZMod p :=
  fun i j ↦ digit p (e i).2.val (A (e i).1 j)

theorem masks_uniform (hq : q = p^L*h) (e : J ↪ I × Fin L) (F : (J → Fin d → P) → ℝ) :
    (𝔼 A : I → Fin d → Q, F (masks p e A)) = 𝔼 Y, F Y := by
  let G := fun y ↦ F (Equiv.curry J (Fin d) P y)
  have hh := uniform hq (vector e) G
  exact (Fintype.expect_equiv (Equiv.curry I (Fin d) Q).symm
    (fun x ↦ F (masks p e x)) _ (fun _ ↦ rfl)).trans
      (hh.trans (Fintype.expect_equiv (Equiv.curry J (Fin d) P) G F (fun _ ↦ rfl)))

end

end FormalProof4FHE.LWE.GSWOneCircular.WordPacking
