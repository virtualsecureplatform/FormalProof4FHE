import FormalProof4FHE.LWE.GSWOneCircularDigitMixLift

/-! # Extracting many columns by subtracting a rounded offset -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.DigitOffset

open OracleComp
open scoped FormalProof4FHE ENNReal
open LeftoverHash (IsTwoUniversal)
open Recycle (Table rows batch encode pack)
open HelperEntropy (high)

open DigitMix

/-! ## Removing the shared offset after rounding -/

section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {r m t : ℕ}
local notation "Input" => Fin r → Fin t
local notation "C" => Tape t r m

def weighted (A : Table G r) (x : Input) := ∑ i, (x i).val • A i

/-- The offset R is sampled independently of A and reused across outputs. -/
def expand (f : G → H) (R : G) (A : Table G r) (c : C) : Table H m :=
  fun j ↦ f (R + weighted A (c j)) - f R

variable [Fintype G] [Fintype H] [DecidableEq H] [NeZero t]
variable [SampleableType G] [SampleableType H]

theorem extract {f : G → H} (hf : Shifts t f) (K : Table G r → Table H m → ProbComp Bool) :
    |(𝔼 R, 𝔼 A, 𝔼 c : C, Pr[= true | K A (expand f R A c)].toReal) -
      𝔼 A, 𝔼 Y, Pr[= true | K A Y].toReal| ≤ cost t r m (Fintype.card H) := by
  let L := fun (B : Table G (r+1)) (Y : Table H m) ↦
    K (fun i ↦ B i.succ) (Y - fun _ ↦ f (B 0))
  have he (B : Table G (r+1)) :
      (𝔼 Y, Pr[= true | L B Y].toReal) =
      𝔼 Y, Pr[= true | K (fun i ↦ B i.succ) Y].toReal :=
    Fintype.expect_equiv (Equiv.subRight (fun _ ↦ f (B 0))) _ _ (fun _ ↦ rfl)
  have hh := mixed hf L
  simp_rw [he] at hh
  have split (D : Table G (r+1) → ℝ) :
      (𝔼 B, D B) = 𝔼 R, 𝔼 A, D (Fin.cons R A) := by
    rw [← Fintype.expect_equiv (Fin.consEquiv (fun _ ↦ G))
      (fun p ↦ D (Fin.cons p.1 p.2)) D (fun _ ↦ rfl),NativePad.avg_prod]
  rw [split,split (fun B ↦ 𝔼 Y, Pr[= true | K (fun i ↦ B i.succ) Y].toReal)] at hh
  simpa only [L,many,DigitMix.hash,mix,Fin.cons_succ,Fin.cons_zero,Pi.sub_def,
    Finset.expect_const Finset.univ_nonempty,expand,weighted] using! hh

end

/-! ## Cancellation of an arbitrary anchor in the phase equation -/

section

variable {p t v n r m : ℕ} [NeZero p] [NeZero t] [NeZero v]
local notation "P" => ZMod p
local notation "Vec" q:arg => Recycle.Vec q n
local notation "mag" => LatticeCrypto.centeredRepr

open GSWSelfKey Prediction Matrix TFHE.NoiseBounds
local notation "K" => Bits n
local notation "sm" => binaryEmbed

local notation "Off" => Recycle.Col p n

def lossWord (t v : ℕ) (s : K) (R : Off) (A : Vec p) (e : P) : ZMod v :=
  top t v (R.2 + (sm s ⬝ᵥ A + e)) - top t v R.2 -
    sm s ⬝ᵥ (mask t v (R.1 + A) - mask t v R.1)

def carry (t : ℕ) (s : K) (R : Off) : P :=
  sm s ⬝ᵥ (remWord t ∘ R.1) - remWord t R.2

theorem loss_identity (hp : p = t*v) (s : K) (R : Off) (A : Vec p) (e : P) :
    high hp (lossWord t v s R A e) =
      e + carry t s (R.1 + A,R.2 + (sm s ⬝ᵥ A + e)) - carry t s R := by
  have hh (X : Vec p) : high hp ∘ mask t v X = X - (remWord t ∘ X) :=
    funext fun i ↦ high_top hp (X i)
  rw [lossWord,dotProduct_sub,map_sub,map_sub,high_top,high_top,map_sub,dot_high,dot_high,
    hh,hh,dotProduct_sub,dotProduct_sub,dotProduct_add]
  simp only [carry]
  abel

theorem carry_bound (s : K) (R : Off) : (mag (carry t s R)).natAbs ≤ n*t+t := by
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add ?_ (rem_le _))
  let M := Matrix.of fun i (_ : Fin 1) ↦ remWord t (R.1 i)
  exact HelperEntropy.inner_bound s M t (fun _ _ ↦ rem_le _) 0

theorem loss_bound (hp : p = t*v) (s : K) (R : Off) (A : Vec p) (e : P) (B : ℕ)
    (he : (mag e).natAbs ≤ t*B) :
    (mag (lossWord t v s R A e)).natAbs ≤ B + 2*(n+1) := by
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos t)
  rw [← high_exact hp,loss_identity]
  refine (centeredRepr_sub_natAbs_le _ _).trans ?_
  refine (Nat.add_le_add ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add he
    (carry_bound _ _))) (carry_bound _ _)).trans_eq ?_
  ring

end

/-! ## Response and error for the offset difference -/

section

variable {p t v n r m : ℕ} [NeZero p] [NeZero t] [NeZero v]
local notation "Vec" q:arg => Recycle.Vec q n
local notation "Seed" => Table (Recycle.Vec p n) r
local notation "In" => Fin r → Fin t
local notation "mag" => LatticeCrypto.centeredRepr

open GSWSelfKey Prediction Matrix TFHE.NoiseBounds
local notation "K" => Bits n
local notation "sm" => binaryEmbed

local notation "Off" => Recycle.Col p n
local notation "Src" => BatchTranscript (ZMod p) n r
local notation "Body" => Fin r → ZMod p
local notation "C" => Tape t r m

/-- Masks and bodies share the same coefficient tape. -/
def assemble (v : ℕ) [NeZero v] (R : Off) (X : Src) (c : C) : BatchTranscript (ZMod v) n m :=
  batch (expand (mask t v) R.1 (rows.symm X.1) c) (expand (top t v) R.2 X.2 c)

omit [NeZero t] [NeZero p] in
theorem packed (R : Off) (A : Table Off r) (c : C) :
    pack (expand (column t v) R A c) = assemble v R (pack A) c := by
  apply Prod.ext
  · ext i j
    change mask t v (R.1 + (weighted A (c j)).1) i - mask t v R.1 i =
      mask t v (R.1 + weighted (fun l ↦ (A l).1) (c j)) i - mask t v R.1 i
    rw [weighted,Prod.fst_sum]
    rfl
  funext j
  change top t v (R.2 + (weighted A (c j)).2) - top t v R.2 =
    top t v (R.2 + weighted (fun l ↦ (A l).2) (c j)) - top t v R.2
  rw [weighted,Prod.snd_sum]
  rfl

omit [NeZero p] [NeZero t] in
theorem body_eq (s : K) (A : Seed) (f : Body) (x : In) :
    weighted (sm s ᵥ* rows A + f) x = sm s ⬝ᵥ weighted A x + weighted f x := by
  simp only [weighted,Pi.add_apply,smul_add,Finset.sum_add_distrib,dotProduct_sum,dotProduct_smul]
  rfl

def errors (v : ℕ) (s : K) (R : Off) (A : Seed) (f : Body) (c : C) : Fin m → ZMod v :=
  fun j ↦ lossWord t v s R (weighted A (c j)) (weighted f (c j))

omit [NeZero t] [NeZero p] in
theorem encoded (s : K) (R : Off) (A : Seed) (f : Body) (c : C) :
    assemble v R (encode (sm s) A f) c =
      encode (sm s) (expand (mask t v) R.1 A c) (errors v s R A f c) := by
  apply Prod.ext
  · rfl
  funext j
  change top t v (R.2 + weighted (sm s ᵥ* rows A + f) (c j)) - top t v R.2 =
    sm s ⬝ᵥ (mask t v (R.1 + weighted A (c j)) - mask t v R.1) +
      lossWord t v s R (weighted A (c j)) (weighted f (c j))
  rw [body_eq,lossWord,add_sub_cancel]

omit [NeZero t] in
theorem weighted_bound (f : Body) (B : ℕ) (hf : ∀ i, (mag (f i)).natAbs ≤ B) (x : In) :
    (mag (weighted f x)).natAbs ≤ t*(r*B) := by
  have hh (i : Fin r) : (mag ((x i).val • f i)).natAbs ≤ t*B := by
    rw [nsmul_eq_mul]
    exact (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul
      ((centeredRepr_natCast_natAbs_le _).trans (x i).isLt.le) (hf _))
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hh i).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

def bound (n r B : ℕ) := r*B + 2*(n+1)

theorem errors_bound (hp : p = t*v) (s : K) (R : Off) (A : Seed) (f : Body) (c : C)
    (B : ℕ) (hf : ∀ i, (mag (f i)).natAbs ≤ B) (j : Fin m) :
    (mag (errors v s R A f c j)).natAbs ≤ bound n r B :=
  loss_bound hp _ _ _ _ _ (weighted_bound _ _ hf _)

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitOffset
