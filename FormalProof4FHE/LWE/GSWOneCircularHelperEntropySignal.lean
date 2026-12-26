import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyBound
import FormalProof4FHE.LWE.GSWOneCircularStoredParityHashGates

/-! # Lifting a short mask and filling the low digits

For q = u v the high part comes from random binary subset sums at
modulus v. Independent low digits restore the full target mask law up
to the leftover hash bound. The same subset choices are used in all rows. -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

variable {n d r m q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "M" => Matrix (Fin n) (Fin m)
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "mag" => LatticeCrypto.centeredRepr

/-- The high part is additive, including at modular wraparound. -/
def high (hq : q = u * v) : V →+ R where
  toFun z := ↑(u*z.val)
  map_zero' := by simp
  map_add' x y := by
    simp only [ZMod.val_add,← Nat.mul_mod_mul_left _ _ _,← hq,
      Nat.cast_add,Nat.mul_add,ZMod.natCast_mod]

def join (q : ℕ) (c : M U) (A : M V) : M (ZMod q) :=
  Matrix.of fun i j ↦ ((c i j).val:ZMod q) + ↑(u * (A i j).val)

theorem join_bijective (hq : q = u*v) :
    Function.Bijective (fun x : M U × M V ↦ join q x.1 x.2) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro A
    refine ⟨(Matrix.of fun i j ↦ ((A i j).val : U),
      Matrix.of fun i j ↦ ((A i j).val / u : ℕ)),?_⟩
    ext i j
    have ht := (Nat.div_lt_iff_lt_mul (NeZero.pos u)).mpr
      (show (A i j).val < v*u from (A i j).val_lt.trans_eq (hq.trans (Nat.mul_comm _ _)))
    simp only [join,Matrix.of_apply,ZMod.val_natCast,Nat.mod_eq_of_lt ht,← Nat.cast_add,
      Nat.mod_add_div,ZMod.natCast_zmod_val]
  rw [Fintype.card_prod,Fintype.card_congr (Recycle.rows (q := u)).symm,
    Fintype.card_congr (Recycle.rows (q := v)).symm,Fintype.card_congr (Recycle.rows (q := q)).symm]
  simp only [Recycle.Table,Recycle.Vec,Fintype.card_fun,ZMod.card,hq,mul_pow]

theorem uniform (hq : q = u*v) (F : M R → ℝ) :
    (𝔼 A, F A) = 𝔼 c : M U, 𝔼 X : M V, F (join q c X) := by
  have hm := Fintype.expect_equiv (Equiv.ofBijective _ (join_bijective (n := n) (m := m) hq))
    (fun x ↦ F (join q x.1 x.2)) F (fun _ ↦ rfl)
  rwa [← Finset.univ_product_univ,Finset.expect_product,eq_comm] at hm

def expand (q : ℕ) (c : M U) (h : Recycle.Coins r m)
    (A : Matrix (Fin n) (Fin r) V) : M (ZMod q) :=
  join q c (Recycle.rows (Recycle.mix (Recycle.rows.symm A) h))

theorem hashed (hq : q = u*v) (F : M R → Prop) :
    (𝔼 A, flag (F A)) ≤
      (𝔼 c : M U, 𝔼 h : Recycle.Coins r m, 𝔼 X : Matrix (Fin n) (Fin r) V,
        flag (F (expand q c h X))) + Recycle.cost r m (v^n : ℕ) := by
  rw [uniform hq,← Finset.expect_const (ι := M U) Finset.univ_nonempty
    (Recycle.cost r m (v^n : ℕ)),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro c _
  have hm := Amplify.hash_mean (r := r)
    (fun Y ↦ F (join q c (Recycle.rows (q := v) Y)))
  rw [Fintype.expect_equiv Recycle.rows _ (fun X ↦ flag (F (join q c X))) (fun _ ↦ rfl)] at hm
  have he : (𝔼 X : Recycle.Table (Recycle.Vec v n) r, 𝔼 h : Recycle.Coins r m,
      flag (F (join q c (Recycle.rows (Recycle.mix X h))))) =
      𝔼 X : Matrix (Fin n) (Fin r) V, 𝔼 h : Recycle.Coins r m, flag (F (expand q c h X)) :=
    Fintype.expect_equiv Recycle.rows _ _ (fun _ ↦ rfl)
  rw [he] at hm
  rw [Finset.expect_comm (s := (Finset.univ : Finset (Recycle.Coins r m)))]
  simp only [Recycle.Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hm
  linarith only [(abs_le.mp hm).1]

/-! ## Factoring the body through a short linear image -/

section

open TFHE.NoiseBounds
def low (q : ℕ) (c : M U) : M (ZMod q) := Matrix.of fun i j ↦ ((c i j).val : ZMod q)

omit [NeZero q] in
theorem body_join (hq : q = u*v) (s : Bits n) (c : M U) (A : M V) :
    binaryEmbed s ᵥ* join q c A =
      binaryEmbed s ᵥ* low q c + (high hq ∘ (binaryEmbed s ᵥ* A)) := by
  funext j
  simp only [vecMul,dotProduct,Pi.add_apply,Function.comp_apply,map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases he : s i <;> simp [binaryEmbed,he,join,low,high]

omit [NeZero v] in
theorem body_mix (s : Fin n → V) (A : Matrix (Fin n) (Fin r) V)
    (h : Recycle.Coins r m) :
    s ᵥ* Recycle.rows (Recycle.mix (Recycle.rows.symm A) h) = Recycle.mix (s ᵥ* A) h := by
  have hl := congrArg Prod.snd (Recycle.encode_mix s (Recycle.rows.symm A) 0 h)
  have hz : Recycle.mix (0 : Fin r → V) h = 0 := by
    funext j
    simp [Recycle.mix,LeftoverHash.binarySubsetSum]
  simpa only [Recycle.recycle,Recycle.encode,Recycle.batch,Equiv.apply_symm_apply,hz,add_zero]
    using hl.symm

omit [NeZero v] in
theorem mix_add (x y : Fin r → V) (h : Recycle.Coins r m) :
    Recycle.mix (x+y) h = Recycle.mix x h + Recycle.mix y h := by
  funext j
  simp only [Recycle.mix,LeftoverHash.binarySubsetSum,Pi.add_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases h j i <;> simp

def compressed (hq : q = u*v) (h : Recycle.Coins r m) (H : Matrix (Fin d) (Fin r) V)
    (z : Fin d → V) := high hq ∘ Recycle.mix (z ᵥ* H) h

def perturb (hq : q = u*v) (c : M U) (h : Recycle.Coins r m)
    (E : Matrix (Fin n) (Fin r) V) (s : Bits n) :=
  binaryEmbed s ᵥ* low q c + high hq ∘ Recycle.mix (binaryEmbed s ᵥ* E) h

omit [NeZero q] in
theorem factor (hq : q = u*v) (c : M U) (h : Recycle.Coins r m)
    (H : Matrix (Fin d) (Fin r) V) (C : Matrix (Fin n) (Fin d) V)
    (E : Matrix (Fin n) (Fin r) V) (s : Bits n) :
    binaryEmbed s ᵥ* expand q c h (C * H + E) =
      compressed hq h H (binaryEmbed s ᵥ* C) + perturb hq c h E s := by
  rw [expand,body_join hq,body_mix,vecMul_add,← vecMul_vecMul,mix_add]
  funext j
  simp only [compressed,perturb,Function.comp_apply,Pi.add_apply,map_add]
  abel

theorem high_bound (hq : q = u*v) (x : V) : (mag (high hq x)).natAbs ≤ u * (mag x).natAbs := by
  have ht : (high hq x).val = u*x.val :=
    ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos u)).trans_eq hq.symm)
  simp only [LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min,ht]
  rw [← Nat.mul_min_mul_left,Nat.mul_sub,hq]

theorem inner_bound (s : Bits n) (A : M R) (B : ℕ)
    (h : ∀ i j, (mag (A i j)).natAbs ≤ B) (j : Fin m) :
    (mag ((binaryEmbed s ᵥ* A) j)).natAbs ≤ n * B := by
  have he : (binaryEmbed s ᵥ* A) j =
      Recycle.mix (fun i ↦ A i j) (fun _ : Fin 1 ↦ s) 0 := by
    simp only [vecMul,dotProduct,binaryEmbed,Recycle.mix,LeftoverHash.binarySubsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases s i <;> simp
  rw [he]
  exact Recycle.mix_bound _ _ (fun i ↦ h i j) _ _

def magnitude (n r u B : ℕ) := n*u + u*(r*(n*B))

theorem perturb_bound (hq : q = u*v) (c : M U) (h : Recycle.Coins r m)
    (E : Matrix (Fin n) (Fin r) V) (B : ℕ) (he : ∀ i j, (mag (E i j)).natAbs ≤ B)
    (s : Bits n) (j : Fin m) : (mag (perturb hq c h E s j)).natAbs ≤ magnitude n r u B := by
  refine (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact inner_bound s (low q c) u
      (fun i j ↦ (centeredRepr_natCast_natAbs_le _).trans (c i j).val_lt.le) j
  · exact (high_bound hq _).trans (Nat.mul_le_mul_left _
      (Recycle.mix_bound _ _ (inner_bound s E B he) h j))

end

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
