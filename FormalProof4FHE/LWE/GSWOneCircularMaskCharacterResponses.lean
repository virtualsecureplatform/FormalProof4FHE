import FormalProof4FHE.LWE.GSWOneCircularMaskCharacterColumns

/-! # Comparison on uniform LWE masks at fixed secret and error -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskCharacter
open Finset

open MajorityBasis (Degree)
open MajorityAgreement (sign)
open MajorityTransfer (Cube Fits)
open Matrix
open GSWSelfKey Prediction
open CharacterShift (Thin)

/-! ## Freezing one response preserves all other columns -/

section
variable {n a m t d q : ℕ}
local notation "R" => ZMod q
local notation "K" => ZMod 2
local notation "Pos" => Fin a
local notation "Secret" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin a) (ZMod q)
local notation "Body" => Fin a → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n a
local notation "Point" => Cube m t
local notation "Sel" => (Fin t × Fin (2*m+1)) ↪ Fin n

noncomputable def phase (s : Secret) (j : Pos) (A : Mask) : R :=
  (binaryEmbed s ᵥ* A) j

noncomputable def fixed (s : Secret) (j : Pos) (v : Body) (P : Raw → K)
    (A : Mask) (c : R) : ℝ :=
  sign (P (A,Function.update (binaryEmbed s ᵥ* A + v) j c))

theorem freeze (e : Sel) (s : Secret) (hs : ∀ b, s (e b) = true) (j : Pos)
    (v : Body) (A : Mask) (z c : R) (X : Point) :
    Function.update (binaryEmbed s ᵥ* (A + column e j z X) + v) j c =
      Function.update (binaryEmbed s ᵥ* A + v) j c := by
  rw [vecMul_add,effect e s hs]
  funext i
  by_cases h : i = j
  · subst i
    rw [Function.update_self,Function.update_self]
  simp only [Function.update_of_ne h,Pi.add_apply,Pi.single_eq_of_ne h,add_zero]

variable [NeZero q]

theorem thin (e : Sel) (s : Secret) (hs : ∀ b, s (e b) = true) (j : Pos)
    (v : Body) {P : Raw → K} (hp : Degree (rows q n a) d P) (hd : Fits d m) :
    Thin m (MajorityTransfer.factor m ^ t) (phase s j) (fixed s j v P) := by
  refine CharacterShift.thin hd _ _ (fun z X ↦ Equiv.addRight (column e j z X)) ?_ ?_
  · intro z X A
    change phase s j (A + column e j z X) = phase s j A + _
    rw [phase,phase,vecMul_add,effect e s hs,Pi.add_apply,Pi.single_eq_same]
  intro z A c
  refine ⟨_,restrict e j z A (Function.update (binaryEmbed s ᵥ* A + v) j c) hp,fun X ↦ ?_⟩
  change fixed s j v P (A + column e j z X) c = _
  rw [fixed,freeze e s hs]

end

/-! ## Changing one body word by a multiple of a power of two -/

section
variable {n a m t d q : ℕ}
local notation "R" => ZMod q
local notation "K" => ZMod 2
local notation "Pos" => Fin a
local notation "Secret" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin a) (ZMod q)
local notation "Body" => Fin a → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n a
local notation "Sel" => (Fin t × Fin (2*m+1)) ↪ Fin n

theorem insert (s : Secret) (j : Pos) (v : Body) (P : Raw → K) (A : Mask) (z : R) :
    fixed s j v P A (phase s j A + (v j + z)) =
      sign (P (A,binaryEmbed s ᵥ* A + (v + Pi.single j z))) := by
  have he : Function.update (binaryEmbed s ᵥ* A + v) j (phase s j A + (v j + z)) =
      binaryEmbed s ᵥ* A + (v + Pi.single j z) := by
    funext i
    by_cases h : i = j
    · subst i
      simp only [Function.update_self,Pi.add_apply,Pi.single_eq_same,phase]
    simp only [Function.update_of_ne h,Pi.add_apply,Pi.single_eq_of_ne h,add_zero]
  rw [fixed,he]

variable [NeZero q]

noncomputable def mean (s : Secret) (v : Body) (P : Raw → K) : ℝ :=
  𝔼 A : Mask, sign (P (A,binaryEmbed s ᵥ* A + v))

theorem change_one {w L : ℕ} (hq : q = 2^w) (hL : 2*m+1 ≤ L)
    (e : Sel) (s : Secret) (hs : ∀ b, s (e b) = true) (j : Pos)
    (v : Body) {P : Raw → K} (hp : Degree (rows q n a) d P) (hd : Fits d m) (z : R) :
    |mean s (v + Pi.single j (2^L*z)) P - mean s v P| ≤
      (q:ℝ) * (2*MajorityTransfer.factor m ^ t) := by
  have hb := CharacterShift.shift hq hL
    (pow_nonneg (CharacterShift.factor_nonneg m) t) (thin e s hs j v hp hd) z (v j)
  have he (A : Mask) : fixed s j v P A (phase s j A + v j) =
      sign (P (A,binaryEmbed s ᵥ* A + v)) := by
    simpa using insert s j v P A 0
  simpa only [mean,insert,he] using hb

end

/-! ## Hybrid comparison for all columns at fixed noise -/

section
variable {n a m t d q : ℕ}
local notation "R" => ZMod q
local notation "K" => ZMod 2
local notation "Secret" => Bits n
local notation "Body" => Fin a → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n a
local notation "Sel" => (Fin t × Fin (2*m+1)) ↪ Fin n

variable [NeZero q]

theorem change_all {w L : ℕ} (hq : q = 2^w) (hL : 2*m+1 ≤ L)
    (e : Sel) (s : Secret) (hs : ∀ b, s (e b) = true)
    (v : Body) {P : Raw → K} (hp : Degree (rows q n a) d P) (hd : Fits d m) (z : Body) :
    |mean s (v + (2:R)^L • z) P - mean s v P| ≤
      (a:ℝ) * ((q:ℝ) * (2*MajorityTransfer.factor m ^ t)) := by
  let u := (2:R)^L • z
  let shift (i : ℕ) := (NativePublic.front i u : Raw).2
  have h₀ : shift 0 = 0 := by ext; simp [shift,NativePublic.front]
  have h₁ : shift a = u := by ext; simp [shift,NativePublic.front]
  let g (i : ℕ) := mean s (v + shift i) P
  have he := sum_range_sub g a
  rw [← Fin.sum_univ_eq_sum_range] at he
  change |mean s (v+u) P - mean s v P| ≤ _
  rw [← h₁,← show g 0 = mean s v P by simp [g,h₀]]
  change |g a - g 0| ≤ _
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => lhs; rw [← Fintype.card_fin a]
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ ↦ ?_
  have hj : shift (j.val+1) = shift j.val + Pi.single j (2^L*z j) := by
    have hh := NativePublic.front_succ (n := n) j u (u j)
    rw [Function.update_eq_self] at hh
    change (NativePublic.front _ u : Raw).2 = _
    rw [← hh]
    simp only [NativePublic.bump]
    exact add_comm _ _
  simp only [g,hj,← add_assoc]
  exact change_one hq hL e s hs j _ hp hd _

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskCharacter
