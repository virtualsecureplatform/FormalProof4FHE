import FormalProof4FHE.LWE.GSWOneCircularLabelledHashSecurity

/-! # A short combination of the full auxiliary table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SampleHash
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (index)

open ResponsePad (blind translated)

open FirstSample (put)
open Sketch (accept)

open FirstMask (draw)
open CleanSample (tune)

open TaggedExact (table)

open LabelledHash (Coins)
open CleanSample (candidate)

/-! ## A short integer combination of every displayed column -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "Col" => Fin n
local notation "V" => Fin d → ZMod (modulus k)
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "embed" a:arg y:arg => put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y
local notation "Words" => Coins n p
local notation "FullVec" => Option (Fin d) → ZMod (modulus k)
local notation "form" s:arg a:arg => binaryEmbed s ⬝ᵥ a

def coefficients (x : Words) : Ys := fun i ↦ (x i).val

def mask (A : As) (x : Words) : V := A *ᵥ coefficients x

def body (f : Ys) (x : Words) := f ⬝ᵥ coefficients x

def simulate (x : Words) (z : R) (D : Joint) : Test :=
  fun X ↦ D (X, embed (mask X.1 x) (body X.2 x - z))

theorem residual (s : Ks) (A : As) (f z : Ys) (x : Words) :
    body (draw s (f+z) A).2 x - body z x = form s (mask A x) + body f x := by
  simp only [body,draw,add_dotProduct,mask,dotProduct_mulVec]
  abel

theorem small {E : ℕ} {f : Ys} (hf : ∀ i, (mag (f i)).natAbs ≤ E) (x : Words) :
    (mag (body f x)).natAbs ≤ n * (E * 2^p) := by
  refine (centeredRepr_finset_sum_natAbs_le (fun i ↦ f i * coefficients x i) Finset.univ).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, E * 2^p := by
      refine Finset.sum_le_sum fun i _ ↦ (centeredRepr_mul_natAbs_le _ _).trans ?_
      exact Nat.mul_le_mul (hf i) ((centeredRepr_natCast_natAbs_le _).trans (x i).isLt.le)
    _ = _ := by simp

def columns (A : As) (j : Col) : V := fun i ↦ A i j

theorem masks : LabelledHash.Independent (columns (k := k) (d := d) (n := n)) := by
  intro i v
  let A : As := Matrix.of fun l j ↦ if i = j then v l else 0
  refine ⟨Equiv.addRight A,fun B j ↦ ?_⟩
  funext l
  by_cases e : i = j <;> simp [columns,A,e]

theorem masks_hash (A : As) (x : Words) : LabelledHash.hash columns A x = mask A x := by
  funext i
  simp only [LabelledHash.hash,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,columns,mask,
    mulVec,dotProduct,coefficients]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

def augmented (z : Ys) (X : Tr) (j : Col) : FullVec
  | none => X.2 j - z j
  | some i => X.1 i j

theorem shifted (z : Ys) :
    LabelledHash.Independent (augmented (d := d) z) := by
  intro i v
  let X : Tr := (Matrix.of fun l j ↦ if i = j then v (some l) else 0,
    fun j ↦ if i = j then v none else 0)
  refine ⟨Equiv.addRight X,fun Y j ↦ ?_⟩
  funext l
  cases l <;> by_cases e : i = j <;> simp [augmented,X,e]
  abel

theorem project (z : Ys) (X : Tr) (x : Words) (i : Fin d) :
    LabelledHash.hash (augmented z) X x (some i) = mask X.1 x i := by
  rw [← masks_hash]
  simp only [LabelledHash.hash,Finset.sum_apply,Pi.smul_apply,augmented,columns]

theorem scalar (z : Ys) (X : Tr) (x : Words) :
    LabelledHash.hash (augmented z) X x none = body X.2 x - body z x := by
  simp only [LabelledHash.hash,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,augmented,
    body,dotProduct,coefficients,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end

/-! ## Using the row index equality supplied by the table -/

section

variable {m p u k : ℕ} {ι X : Type} [Fintype ι] [Fintype X] [Nonempty X]
  {A : X → Fin m → ι → ZMod (modulus k)}
local notation "V" => ι → ZMod (modulus k)
local notation "d" => Fintype.card ι
local notation "W" => width k

theorem extract [de : DecidableEq ι] {C : Type} [Fintype C] (ha : LabelledHash.Independent A)
    (hp : p ≤ W) (hr : d + u ≤ m) (hm : W*d + u ≤ p*m) (f : Coins m p → C) (D : X → C → V → ℝ)
    (hd : ∀ a l y, D a l y ∈ Set.Icc (0:ℝ) 1) :
    |(𝔼 a, 𝔼 x, D a (f x) (LabelledHash.hash A a x)) - 𝔼 a, 𝔼 x, 𝔼 y, D a (f x) y| ≤
      Real.sqrt ((Fintype.card C : ℝ) * (((p:ℝ)+1) / 2^u)) := by
  have he := LabelledHash.replace ha hp hr hm f D hd
  have h : (fun a b : ι ↦ Classical.propDecidable (a = b)) = de := Subsingleton.elim _ _
  rw [h] at he
  exact he

end

/-! ## Replacing both the mask sum and the uniform input sum -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "W" => width k
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "V" => Fin d → ZMod (modulus k)
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "arm" a:arg => Fin (2*a+1)
variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "embed" a:arg y:arg => put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y
local notation "Words" => Coins n p
local notation "FullVec" => Option (Fin d) → ZMod (modulus k)
local notation "th" D:arg X:arg => (fun Y ↦ D (X,Y))
local notation "point" s:arg f:arg z:arg A:arg => draw s (f+z) A
local notation "challenge" s:arg a:arg e:arg =>
  put c (0 : BatchTranscript (ZMod (modulus k)) d n) a ((binaryEmbed s ⬝ᵥ a) + e)

def Room (k d n p u : ℕ) := p ≤ width k ∧ d+1+u ≤ n ∧ width k * (d+1) + u ≤ p*n

noncomputable def loss (p u B : ℕ) : ℝ :=
  Real.sqrt (((2*B+1:ℕ):ℝ) * (((p:ℝ)+1) / 2^u))

def pad (h : R) (D : Joint) : Joint := fun P ↦ blind h c (th D P.1) P.2

def guess (B : ℕ) (D : Joint) : Joint := fun P ↦ tune c B (th D P.1) P.2

theorem replacement (s : Ks) (f z : Ys) (hr : Room k d n p u)
    (hb : ∀ x : Words, (mag (body f x)).natAbs ≤ B) (D : Joint) :
    |(𝔼 A : As, 𝔼 x : Words, accept (simulate c x (body z x) D (point s f z A))) -
      𝔼 A : As, 𝔼 x : Words, 𝔼 a : V, accept (D (point s f z A,challenge s a (body f x)))| ≤
      loss p u B := by
  choose g hg using fun x ↦ CleanSample.hit (hb x)
  have hd : Fintype.card (Fin d) + u ≤ n := by
    rw [Fintype.card_fin]
    exact (Nat.add_le_add_right (Nat.le_succ _) _).trans hr.2.1
  have hm : W * Fintype.card (Fin d) + u ≤ p*n := by
    rw [Fintype.card_fin]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ d)) _).trans hr.2.2
  have he := extract (masks (k := k) (d := d) (n := n)) hr.1 hd hm g
    (fun A l a ↦ accept (D (point s f z A,challenge s a (candidate B l))))
    (fun _ _ _ ↦ AdaptiveWords.accept_range _)
  simp only [masks_hash,← hg,Fintype.card_fin] at he
  have hm' (A : As) : (point s f z A).1 = A := rfl
  simp only [simulate,residual,hm',loss]
  exact he

noncomputable def target (D : Joint) :=
  𝔼 X : Tr, 𝔼 y : FullVec, accept (D (X,embed (fun i ↦ y (some i)) (y none)))

theorem ideal_score (G : Test) : score ideal G = 𝔼 X, accept (G X) := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,Sketch.accept]

theorem independent (z : Ys) (hr : Room k d n p u) (B : ℕ) (D : Joint) :
    |(𝔼 x : Words, score ideal (simulate c x (body z x) D)) - target c D| ≤ loss p u B := by
  have hd : Fintype.card (Option (Fin d)) + u ≤ n := by
    simpa only [Fintype.card_option,Fintype.card_fin] using hr.2.1
  have hm : W * Fintype.card (Option (Fin d)) + u ≤ p*n := by
    simpa only [Fintype.card_option,Fintype.card_fin] using hr.2.2
  have he := extract (shifted (d := d) z) hr.1 hd hm (fun _ : Words ↦ (0:arm B))
    (fun X _ y ↦ accept (D (X,embed (fun i ↦ y (some i)) (y none))))
    (fun _ _ _ ↦ AdaptiveWords.accept_range _)
  simp only [project,scalar,Finset.expect_const Finset.univ_nonempty,Fintype.card_fin] at he
  rw [Finset.expect_comm] at he
  simp only [ideal_score,simulate,target,loss]
  exact he

theorem target_same (h : R) (D : Joint) : target c (pad c h D) = target c D := by
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  simp only [pad,blind,Color.mix,translated,Sketch.accept,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,ResponsePad.rotate]
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro v _
  let t : FullVec := fun i ↦ match i with
    | none => h*v
    | some _ => 0
  refine Fintype.expect_equiv (Equiv.addRight t) _ _ fun y ↦ ?_
  simp only [Equiv.coe_addRight,Pi.add_apply,t,add_zero]

theorem uniform (z : Ys) (hr : Room k d n p u) (B : ℕ) (h : R) (D : Joint) :
    |(𝔼 x : Words, score ideal (simulate c x (body z x) D)) -
      𝔼 x : Words, score ideal (simulate c x (body z x) (pad c h D))| ≤ 2 * loss p u B := by
  have he := independent c z hr B (pad c h D)
  rw [target_same,abs_sub_comm] at he
  rw [two_mul]
  exact (abs_sub_le _ (target c D) _).trans (add_le_add (independent c z hr B D) he)

end

end FormalProof4FHE.LWE.GSWOneCircular.SampleHash
