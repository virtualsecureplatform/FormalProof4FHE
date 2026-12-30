import FormalProof4FHE.LWE.GSWOneCircularGateGrowthSecurity

/-! # A secret-independent rounding error for a binary LWE table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitRound
open OracleComp Matrix Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment TFHE.NoiseBounds
open HelperEntropy (low high join)

/-! ## The quotient after removing low mask digits -/

section
variable {n m q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v

def chop (u v : ℕ) (x : R) : ZMod v := ((x.val / u : ℕ) : ZMod v)

theorem split (hq : q = u*v) (x : R) :
    x = ((x.val:U).val:R) + high hq (chop u v x) := by
  have ht : x.val / u < v := (Nat.div_lt_iff_lt_mul (NeZero.pos u)).mpr
    (x.val_lt.trans_eq (hq.trans (Nat.mul_comm _ _)))
  simp only [chop,high,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ZMod.val_natCast,
    Nat.mod_eq_of_lt ht,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

omit [NeZero q] in
theorem chop_join (hq : q = u*v) (x : U) (y : V) :
    chop u v ((x.val : R) + high hq y) = y := by
  have he : x.val + u*y.val < q := by
    rw [hq]
    exact (Nat.add_lt_add_right x.val_lt (u*y.val)).trans_le
      (by rw [add_comm,← Nat.mul_succ]; exact Nat.mul_le_mul_left _ y.val_lt)
  change (((((x.val:R)+↑(u*y.val)).val/u : ℕ)) : V) = y
  rw [← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt he,
    Nat.add_mul_div_left _ _ (NeZero.pos u),Nat.div_eq_of_lt x.val_lt,zero_add,
    ZMod.natCast_zmod_val]

theorem chop_add (hq : q = u*v) (x : R) (y : V) :
    chop u v (x + high hq y) = chop u v x + y := by
  conv_lhs => rw [split hq x,add_assoc,← map_add,chop_join]

end

/-! ## The rounding remainder selects one uniform digit per coordinate -/

section
variable {n m q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "M" => Matrix (Fin n) (Fin m)
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "Y" => Fin m → ZMod q
local notation "Z" => Fin m → ZMod v
local notation "Big" => BatchTranscript (ZMod q) n m
local notation "Small" => BatchTranscript (ZMod v) n m

def pick (s : Bits n) (B C : M U) : M U :=
  Matrix.of fun i j ↦ if s i then C i j else B i j

omit [NeZero u] in
theorem back (s : Bits n) (B C : M U) :
    pick s (pick s B C) (pick s C B) = B := by
  ext i j
  cases h : s i <;> simp [pick,h]

def permute (s : Bits n) : M U × M U ≃ M U × M U where
  toFun x := (pick s x.1 x.2,pick s x.2 x.1)
  invFun x := (pick s x.1 x.2,pick s x.2 x.1)
  left_inv _ := Prod.ext (back s _ _) (back s _ _)
  right_inv _ := Prod.ext (back s _ _) (back s _ _)

theorem uniform_pick (s : Bits n) (F : M U → ℝ) :
    (𝔼 B, 𝔼 C, F (pick s B C)) = 𝔼 B, F B := by
  have he := Fintype.expect_equiv (permute s) (fun x ↦ F (pick s x.1 x.2))
    (fun x ↦ F x.1) (fun _ ↦ rfl)
  rw [NativePad.avg_prod,NativePad.avg_prod (fun x : M U × M U ↦ F x.1)] at he
  simpa only [Finset.expect_const Finset.univ_nonempty] using he

def tally (q : ℕ) (B : M U) : Fin m → ZMod q :=
  fun j ↦ ∑ i, ((B i j).val:ZMod q)

omit [NeZero q] in
theorem selected (s : Bits n) (B C : M U) :
    binaryEmbed s ᵥ* low q C - binaryEmbed s ᵥ* low q B + tally q B =
      tally q (pick s B C) := by
  funext j
  simp only [Pi.add_apply,Pi.sub_apply,vecMul,dotProduct,tally,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : s i <;> simp [binaryEmbed,h,low,pick]

def encrypt (s : Bits n) (f : Y) (A : M R) : Big :=
  (A,binaryEmbed s ᵥ* A + f)

def roundTable (v : ℕ) (B : M U) (γ : Y) (X : Big) : BatchTranscript (ZMod v) n m :=
  (Matrix.of fun i j ↦ chop u v ((X.1 + low q B) i j),
    chop u v ∘ (X.2 + tally q B + γ))

theorem round_at (hq : q = u*v) (s : Bits n) (z : Z) (B C : M U) (A : M V) (f γ : Y) :
    roundTable v B γ (encrypt s (high hq ∘ z + f) (join q C A - low q B)) =
      encrypt s (z + chop u v ∘ (tally q (pick s B C) + (f+γ))) A := by
  refine Prod.ext ?_ ?_
  · ext i j
    simp only [roundTable,encrypt,sub_add_cancel,Matrix.of_apply]
    exact chop_join hq (C i j) (A i j)
  have he : binaryEmbed s ᵥ* (join q C A - low q B) + (high hq ∘ z + f) + tally q B + γ =
      (tally q (pick s B C) + (f+γ)) + (high hq ∘ (binaryEmbed s ᵥ* A + z)) := by
    rw [vecMul_sub,HelperEntropy.body_join hq,← selected]
    rw [show high hq ∘ (binaryEmbed s ᵥ* A + z) =
      high hq ∘ (binaryEmbed s ᵥ* A) + high hq ∘ z from funext fun _ ↦ map_add _ _ _]
    abel
  funext j
  simp only [roundTable,encrypt,he,Function.comp_apply,Pi.add_apply,chop_add hq]
  abel

theorem uniform (hq : q = u*v) (s : Bits n) (z : Z) (f γ : Y) (F : Small → ℝ) :
    (𝔼 B : M U, 𝔼 A : M R,
      F (roundTable v B γ (encrypt s (high hq ∘ z + f) A))) =
    𝔼 C : M U, 𝔼 A : M V, F (encrypt s (z + chop u v ∘ (tally q C + (f+γ))) A) := by
  rw [← uniform_pick s (fun C : M U ↦ 𝔼 A : M V,
    F (encrypt s (z + chop u v ∘ (tally q C + (f+γ))) A))]
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  rw [← Fintype.expect_equiv (Equiv.subRight (low q B))
    (fun A ↦ F (roundTable v B γ (encrypt s (high hq ∘ z + f) (A - low q B))))
    _ (fun _ ↦ rfl),HelperEntropy.uniform hq]
  simp only [round_at hq]

end

/-! ## The centered error law at the smaller modulus -/

section
variable {n m q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "M" => Matrix (Fin n) (Fin m)
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "Y" => Fin m → ZMod q
local notation "mag" => LatticeCrypto.centeredRepr

omit [NeZero q] [NeZero u] in
theorem high_nat (hq : q = u*v) (a : ℕ) : high hq (a:V) = (↑(u*a):R) := by
  change (↑(u*(a:V).val):R) = _
  rw [ZMod.val_natCast,← Nat.mul_mod_mul_left,← hq,ZMod.natCast_mod]

omit [NeZero q] in
theorem chop_nat (hq : q = u*v) (a : ℕ) : chop u v (a:R) = (↑(a/u):V) := by
  rw [← chop_join hq (a:U) (↑(a/u):V),high_nat,ZMod.val_natCast,← Nat.cast_add,Nat.mod_add_div]

def residue (v : ℕ) (x : Fin n → U) (a : Fin (2*u+1)) : ZMod v :=
  (↑(((∑ i, (x i).val) + a.val) / u) : ZMod v) - ↑(n/2+1:ℕ)

def jitter (n u : ℕ) (γ : Y) : Y := fun j ↦ γ j - ↑(u*(n/2))

theorem residue_at (hq : q = u*v) (C : M U) (a : Fin m → Fin (2*u+1)) :
    chop u v ∘ (tally q C + jitter n u (UniformInterval.value q u ∘ a)) =
      fun j ↦ residue v (fun i ↦ C i j) (a j) := by
  funext j
  let x := (∑ i, (C i j).val) + (a j).val
  have ht : tally q C j + jitter n u (UniformInterval.value q u ∘ a) j =
      (x:R) + high hq (-(↑(n/2+1:ℕ):V)) := by
    rw [map_neg,high_nat,Nat.mul_add,mul_one]
    simp only [x,tally,jitter,Function.comp_apply,UniformInterval.value,Nat.cast_add,Nat.cast_sum]
    abel
  simp only [Function.comp_apply,Pi.add_apply,ht,chop_add hq,chop_nat hq]
  rw [residue,sub_eq_add_neg]

def error (n u v : ℕ) [NeZero u] : ProbComp (ZMod v) := do
  let x ← $ᵗ (Fin n → ZMod u)
  let a ← $ᵗ Fin (2*u+1)
  return residue v x a

theorem magnitude (x : Fin n → U) (a : Fin (2*u+1)) :
    (mag (residue v x a)).natAbs ≤ n/2 + 2 := by
  let y := ((∑ i, (x i).val) + a.val) / u
  have hs : (∑ i, (x i).val) ≤ n*u := by
    simpa using Finset.sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ ↦ (x i).val_lt.le)
  have hy : y ≤ n+2 := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (NeZero.pos u)).mpr ?_)
    rw [Nat.succ_mul (n+2),Nat.add_mul n 2]
    have := NeZero.pos u
    omega
  have he : residue v x a = ((↑y - ↑(n/2+1:ℕ) : ℤ) : V) := by
    simp only [residue,Int.cast_sub,Int.cast_natCast,y]
  rw [he]
  refine (centeredRepr_intCast_natAbs_le _).trans ?_
  clear he
  clear_value y
  rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs,abs_le]
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitRound
