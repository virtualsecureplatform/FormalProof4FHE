import FormalProof4FHE.LWE.GSWOneCircularDigitMixDigits

/-! # The linear equation after truncation -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.DigitMix

open OracleComp
open scoped FormalProof4FHE ENNReal
open LeftoverHash (IsTwoUniversal)
open Recycle (Table rows batch encode pack)
open HelperEntropy (high)

/-! ## The error introduced by cutting the lower digits -/

section

variable {p t v n r m : ℕ} [NeZero p] [NeZero t] [NeZero v]
local notation "P" => ZMod p
local notation "V" => ZMod v
local notation "Vec" q:arg => Recycle.Vec q n
local notation "mag" => LatticeCrypto.centeredRepr

open GSWSelfKey Prediction Matrix TFHE.NoiseBounds
local notation "K" => Bits n
local notation "sm" => binaryEmbed

theorem high_exact (hp : p = t*v) (x : V) :
    (mag (high hp x)).natAbs = t * (mag x).natAbs := by
  have ht : (high hp x).val = t*x.val :=
    ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos t)).trans_eq hp.symm)
  simp only [LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min,ht]
  rw [← Nat.mul_min_mul_left,Nat.mul_sub,hp]

def remWord (t : ℕ) (x : P) : P := ((x.val % t : ℕ) : P)

theorem rem_le (x : P) : (mag (remWord t x)).natAbs ≤ t :=
  (centeredRepr_natCast_natAbs_le _).trans (Nat.mod_lt _ (NeZero.pos t)).le

theorem high_top (hp : p = t*v) (x : P) : high hp (top t v x) = x - remWord t x := by
  rw [eq_sub_iff_add_eq,add_comm]
  exact split hp x

omit [NeZero p] [NeZero t] in
theorem dot_high (hp : p = t*v) (s : K) (A : Vec v) :
    high hp (sm s ⬝ᵥ A) = sm s ⬝ᵥ (high hp ∘ A) := by
  rw [dotProduct,map_sum,dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases he : s i <;> simp [binaryEmbed,he]

def err (t v : ℕ) (s : K) (A : Vec p) (e : P) : ZMod v :=
  top t v (sm s ⬝ᵥ A + e) - sm s ⬝ᵥ mask t v A

theorem err_identity (hp : p = t*v) (s : K) (A : Vec p) (e : P) :
    high hp (err t v s A e) =
      e + sm s ⬝ᵥ (remWord t ∘ A) - remWord t (sm s ⬝ᵥ A + e) := by
  have hh : high hp ∘ mask t v A = A - (remWord t ∘ A) :=
    funext fun i ↦ high_top hp (A i)
  rw [err,map_sub,high_top,dot_high,hh,dotProduct_sub]
  abel

theorem err_bound (hp : p = t*v) (s : K) (A : Vec p) (e : P) (B : ℕ)
    (he : (mag e).natAbs ≤ t*B) :
    (mag (err t v s A e)).natAbs ≤ B + n + 1 := by
  have hi : (mag (sm s ⬝ᵥ (remWord t ∘ A))).natAbs ≤ n*t := by
    let M := Matrix.of fun i (_ : Fin 1) ↦ remWord t (A i)
    exact HelperEntropy.inner_bound s M t (fun _ _ ↦ rem_le _) 0
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos t)
  rw [← high_exact hp,err_identity]
  refine (centeredRepr_sub_natAbs_le _ _).trans ?_
  refine (Nat.add_le_add ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add he hi))
    (rem_le _)).trans_eq ?_
  ring

end

/-! ## Mixing a batch and bounding the error for every tape -/

section

variable {p t v n r m : ℕ} [NeZero p] [NeZero t] [NeZero v]
local notation "Vec" q:arg => Recycle.Vec q n
local notation "Seed" => Table (Recycle.Vec p n) (r+1)
local notation "In" => Fin r → Fin t
local notation "mag" => LatticeCrypto.centeredRepr

open GSWSelfKey Prediction Matrix TFHE.NoiseBounds
local notation "K" => Bits n
local notation "sm" => binaryEmbed

local notation "Src" => BatchTranscript (ZMod p) n (r+1)
local notation "Body" => Fin (r+1) → ZMod p
local notation "C" => Tape t r m

/-- The same coefficients and high-digit map apply to masks and bodies. -/
def recycle (v : ℕ) [NeZero v] (X : Src) (c : C) : BatchTranscript (ZMod v) n m :=
  batch (many (mask t v) (rows.symm X.1) c) (many (top t v) X.2 c)

omit [NeZero t] [NeZero p] in
theorem pack_many (A : Table (Recycle.Col p n) (r+1)) (c : C) :
    pack (many (column t v) A c) = recycle v (pack A) c := by
  apply Prod.ext
  · ext i j
    change mask t v (mix A (c j)).1 i = mask t v (mix (fun l ↦ (A l).1) (c j)) i
    rw [mix,Prod.fst_add,Prod.fst_sum]
    rfl
  funext j
  change top t v (mix A (c j)).2 = top t v (mix (fun l ↦ (A l).2) (c j))
  rw [mix,Prod.snd_add,Prod.snd_sum]
  rfl

omit [NeZero p] [NeZero t] in
theorem mix_body (s : K) (A : Seed) (f : Body) (x : In) :
    mix (sm s ᵥ* rows A + f) x = sm s ⬝ᵥ mix A x + mix f x := by
  rw [mix_add]
  simp only [mix,dotProduct_add,dotProduct_sum,dotProduct_smul]
  rfl

def residual (v : ℕ) (s : K) (A : Seed) (f : Body) (c : C) : Fin m → ZMod v :=
  fun j ↦ err t v s (mix A (c j)) (mix f (c j))

omit [NeZero t] [NeZero p] in
theorem encode_many (s : K) (A : Seed) (f : Body) (c : C) :
    recycle v (encode (sm s) A f) c =
      encode (sm s) (many (mask t v) A c) (residual v s A f c) := by
  apply Prod.ext
  · rfl
  funext j
  change top t v (mix (sm s ᵥ* rows A + f) (c j)) =
    sm s ⬝ᵥ mask t v (mix A (c j)) + err t v s (mix A (c j)) (mix f (c j))
  rw [mix_body,err,add_sub_cancel]

theorem mix_bound (f : Body) (B : ℕ) (hf : ∀ i, (mag (f i)).natAbs ≤ B) (x : In) :
    (mag (mix f x)).natAbs ≤ t*((r+1)*B) := by
  have hh (i : Fin r) : (mag ((x i).val • f i.succ)).natAbs ≤ t*B := by
    rw [nsmul_eq_mul]
    exact (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul
      ((centeredRepr_natCast_natAbs_le _).trans (x i).isLt.le) (hf _))
  have ht := Nat.le_mul_of_pos_left B (NeZero.pos t)
  rw [mix]
  refine (centeredRepr_add_natAbs_le _ _).trans (le_trans (Nat.add_le_add
    ((hf _).trans ht) ((centeredRepr_finset_sum_natAbs_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hh i))) ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

def noise (n r B : ℕ) := (r+1)*B + n + 1

theorem residual_bound (hp : p = t*v) (s : K) (A : Seed) (f : Body) (c : C)
    (B : ℕ) (hf : ∀ i, (mag (f i)).natAbs ≤ B) (j : Fin m) :
    (mag (residual v s A f c j)).natAbs ≤ noise n r B :=
  err_bound hp _ _ _ _ (mix_bound _ _ hf _)

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitMix
