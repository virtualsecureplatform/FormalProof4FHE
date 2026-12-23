import FormalProof4FHE.LWE.GSWOneCircularMaskCellShared

/-! # Composing quadratic stars with an additive loss -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Compose
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment

variable {q d m : ℕ} [NeZero q] (a : ℕ)
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "Phases" => Recycle.Vec q (d.choose 2)

/-- Erase the products touching S, leaving a clique on its complement. -/
def rest (S : Finset (Fin d)) (s : Bits d) : Phases :=
  Triangle.signal a s - part a s (fun i ↦ decide (i ∈ S))

/-- Guess only the bit at i. Corrections are confined to the still present edges. -/
def patch (S : Finset (Fin d)) (i : Fin d) (b : Bool) : Tri :=
  let H : Tri := tangent a (fun j ↦ if j = i then b else false)
  let live := fun c : Fin (d.choose 2) ↦ (Half.pair c).1 ∉ S ∧ (Half.pair c).2 ∉ S
  (fun j c ↦ if live c then H.1 j c else 0, fun c ↦ if live c then H.2 c else 0)

omit [NeZero q] in
theorem step (S : Finset (Fin d)) (i : Fin d) (s : Bits d) (L : Tri) :
    rest a S s + payload L s =
      rest a (insert i S) s + payload (L + patch a S i (s i)) s := by
  have he : (fun j ↦ if j = i then s i else false) =
      record s (fun j ↦ decide (j = i)) := by
    funext j
    by_cases h : j = i <;> simp [h,record]
  have ha : payload (q := q) (L + patch a S i (s i)) s =
      payload L s + payload (patch a S i (s i)) s := by
    simp only [payload,Prod.fst_add,Prod.snd_add,vecMul_add]
    abel
  rw [ha]
  funext c
  let u := (Half.pair c).1
  let v := (Half.pair c).2
  have hp : payload (q := q) (patch a S i (s i)) s c =
      if u ∉ S ∧ v ∉ S then part a s (fun j ↦ decide (j = i)) c else 0 := by
    rw [← exact_part]
    simp only [patch,he,payload]
    split <;> rename_i h <;> unfold u v at h <;> simp [h,vecMul,dotProduct]
  simp only [rest,Pi.add_apply,Pi.sub_apply,hp,part,u,v,Finset.mem_insert]
  by_cases h : (Half.pair c).1 ∈ S
  · simp [h]
  by_cases k : (Half.pair c).2 ∈ S
  · simp [k]
  simp [h,k]

variable (χ : ProbComp (ZMod q))
local notation "Base" => BatchTranscript (ZMod q) d m
local notation "Input" => Bits d × Base
variable (F : Recycle.Vec q (d.choose 2) → Bits d × BatchTranscript (ZMod q) d m → ℝ)

noncomputable def branchValue (S : Finset (Fin d)) (L : Tri) (x : Input) :=
  F (rest a S x.1 + payload L x.1) x

noncomputable def energy (S : Finset (Fin d)) (L : Tri) :=
  expectation (Pair.instanceDraw d m χ) (fun x ↦ branchValue a F S L x)

noncomputable def gain (S : Finset (Fin d)) (L : Tri) (i : Fin d) (b : Bool) :=
  expectation (Pair.instanceDraw d m χ) fun x ↦
    if x.1 i = b then 0 else
      branchValue a F (insert i S) (L + patch a S i (!b)) x -
      branchValue a F (insert i S) (L + patch a S i b) x

theorem split_gain (S : Finset (Fin d)) (L : Tri) (i : Fin d) (b : Bool) :
    energy a χ F S L = energy a χ F (insert i S) (L + patch a S i b) +
      gain a χ F S L i b := by
  unfold energy gain
  rw [← sub_eq_iff_eq_add',← SquaredBias.expectation_sub]
  apply congrArg (expectation _)
  funext x
  unfold branchValue
  rw [step a S i x.1 L]
  cases h : x.1 i <;> cases b <;> simp


/-- Only corrections produced by previous eliminations are needed. -/
inductive Reach (a : ℕ) : Finset (Fin d) → Tri → Prop
  | start : Reach a ∅ 0
  | next {S : Finset (Fin d)} {L : Tri} (i : Fin d) (hi : i ∉ S) (b : Bool) :
      Reach a S L → Reach a (insert i S) (L + patch a S i b)

theorem compose (β δ : ℝ) (h : ℕ) (hβ : 0 ≤ β)
    (pos : ∀ v x, 0 ≤ F v x)
    (base : ∀ L : Tri, expectation (Pair.instanceDraw d m χ) (fun x ↦
      F (payload L x.1) x) ≤ β)
    (progress : ∀ S : Finset (Fin d), S.card + h < d → ∀ L : Tri, Reach a S L →
      ∃ i ∉ S, ∃ b, gain a χ F S L i b ≤ δ) :
    expectation (Pair.instanceDraw d m χ) (fun x ↦ F (Triangle.signal a x.1) x) ≤
      2^h * β + (↑(d - h) : ℝ) * δ := by
  have aux (k : ℕ) (S : Finset (Fin d)) (hk : S.card + k = d) (L : Tri) (hr : Reach a S L) :
      energy a χ F S L ≤ 2^(min k h) * β + (↑(k - h) : ℝ) * δ := by
    induction k generalizing S L with
    | zero =>
      have hs : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hk)
      have hz (s : Bits d) : rest (q := q) a Finset.univ s = 0 := by
        ext c
        simp [rest,part]
      simpa [hs,energy,branchValue,hz] using base L
    | succ k ih =>
      by_cases hh : k < h
      · obtain ⟨i,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := S) (t := Finset.univ) (by simp; omega) |>.imp fun i hi ↦ hi.2
        have ht (b : Bool) := ih (insert i S) (by rw [Finset.card_insert_of_notMem hi]; omega)
          (L + patch a S i b) (.next i hi b hr)
        have hp : energy a χ F S L ≤
            energy a χ F (insert i S) (L + patch a S i true) +
            energy a χ F (insert i S) (L + patch a S i false) := by
          unfold energy
          rw [← expectation_add]
          apply Span.mono_E
          intro x
          unfold branchValue
          rw [step a S i x.1 L]
          cases x.1 i
          · exact le_add_of_nonneg_left (pos _ _)
          · exact le_add_of_nonneg_right (pos _ _)
        rw [min_eq_left hh]
        have h₁ := ht true
        have h₂ := ht false
        rw [min_eq_left hh.le] at h₁ h₂
        simp only [pow_succ,Nat.sub_eq_zero_of_le hh,Nat.sub_eq_zero_of_le hh.le,
          Nat.cast_zero,zero_mul,add_zero] at h₁ h₂ ⊢
        linarith
      have hs : S.card + h < d := by omega
      obtain ⟨i,hi,b,hb⟩ := progress S hs L hr
      have ht := ih (insert i S) (by rw [Finset.card_insert_of_notMem hi]; omega)
        (L + patch a S i b) (.next i hi b hr)
      rw [min_eq_right (by omega : h ≤ k)] at ht
      rw [min_eq_right (by omega : h ≤ k+1),split_gain a χ F S L i b,
        show k+1-h = k-h+1 by omega,Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact add_le_add ht hb
  have hz (s : Bits d) : rest (q := q) a ∅ s = Triangle.signal a s := by
    ext c
    simp [rest,part]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (min_le_right d h)) hβ) _)
  simpa [energy,branchValue,hz,payload] using aux d ∅ (by simp) 0 .start

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Arithmetic
variable {r : ℕ → ℕ} (P : Polynomial ℕ)

/-- A large full response forces both signed gains to be large simultaneously
at every remaining index of one reachable residual clique. -/
theorem alternative (hr : ∀ k, r k ≤ dimension k) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (t : Recycle.Coins ((r k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k))
        (h : ℕ) (δ : ℝ),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (hr k))
            (0,v) t i z y x)^2
        expectation (Pair.instanceDraw (r k) (auxCount k) (narrow k))
          (fun x ↦ G (Triangle.signal (cutoff k) x.1) x) ≤
            2^h * ε k + (↑(r k - h) : ℝ) * δ ∨
        ∃ S : Finset (Fin (r k)), S.card + h < r k ∧ ∃ L : TableAt r k,
          Reach (cutoff k) S L ∧ ∀ j ∉ S, ∀ b,
            δ < gain (cutoff k) (narrow k) G S L j b := by
  obtain ⟨ε,he,hu⟩ := uniform_square P hr hl
  refine ⟨ε,he,?_⟩
  intro k D hd E t i z y h δ G
  have hj : Function.Injective (slots k (hr k)) :=
    fun _ _ ha ↦ Fin.ext (congrArg (Fin.val (n := auxCount k)) ha)
  have hb (L : TableAt r k) :
      expectation (Pair.instanceDraw (r k) (auxCount k) (narrow k))
        (fun x ↦ G (payload L x.1) x) ≤ ε k :=
    (normalize (narrow k) (cutoff k) (native k) (publicSamples k) E D _ L t i z y hj).le.trans
      (hu k D hd E _ L t i z y)
  have hp : 0 ≤ ε k := by
    refine le_trans ?_ (hb 0)
    rw [← expectation_const (Pair.instanceDraw (r k) (auxCount k) (narrow k)) (0 : ℝ)]
    exact Span.mono_E _ fun x ↦ sq_nonneg _
  refine or_iff_not_imp_right.mpr fun hno ↦ ?_
  push Not at hno
  exact compose (cutoff k) (narrow k) G (ε k) δ h hp (fun _ _ ↦ sq_nonneg _) hb hno

theorem full_response (hr : ∀ k, r k ≤ dimension k) (hl : Hard r)
    (h : ℕ → ℕ) (Q : Polynomial ℕ) (hq : ∀ k, 2^(h k) ≤ Q.eval k)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (progress : ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (t : Recycle.Coins ((r k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (hr k))
            (0,v) t i z y x)^2
        ∀ S : Finset (Fin (r k)), S.card + h k < r k → ∀ L : TableAt r k,
          Reach (cutoff k) S L → ∃ j ∉ S, ∃ b,
            gain (cutoff k) (narrow k) G S L j b ≤ δ k) :
    ∃ η : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (t : Recycle.Coins ((r k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        expectation (Pair.instanceDraw (r k) (auxCount k) (narrow k)) (fun x ↦
          |response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (hr k))
            (0,Triangle.signal (cutoff k) x.1) t i z y x|) ≤ η k := by
  obtain ⟨ε,he,ha⟩ := alternative P hr hl
  let B := fun k ↦ (2 : ℝ)^h k * ε k + (↑(r k - h k) : ℝ) * δ k
  refine ⟨fun k ↦ Real.sqrt (B k),?_,?_⟩
  · have mul_decay (f : ℕ → ℝ) (n : ℕ → ℕ) (R : Polynomial ℕ)
        (hn : ∀ k, n k ≤ R.eval k) (hf : negligible (fun k ↦ ENNReal.ofReal (f k))) :
        negligible (fun k ↦ ENNReal.ofReal ((n k : ℝ) * f k)) := by
      refine negligible_of_le ?_ (negligible_polynomial_mul hf R)
      intro k
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      exact mul_le_mul_left (by exact_mod_cast hn k) _
    have hu : negligible (fun k ↦ ENNReal.ofReal (B k)) := by
      have h₁ := mul_decay ε _ Q hq he
      have h₂ := mul_decay δ (fun k ↦ r k - h k) (2 * (Polynomial.X+1)^5) (by
        intro k
        refine (Nat.sub_le _ _).trans ((hr k).trans ?_)
        simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
          RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]) hδ
      simpa [B] using negligible_ofReal_add h₁ h₂
    refine SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _) (negligible_of_le ?_ hu)
    intro k
    by_cases hb : 0 ≤ B k
    · rw [Real.sq_sqrt hb]
    · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hb)]
  intro k D hd E t i z y
  have hb := (ha k D hd E t i z y (h k) (δ k)).resolve_right (by
    rintro ⟨S,hs,L,hl',hbad⟩
    obtain ⟨j,hj,b,hb⟩ := progress k D hd E t i z y S hs L hl'
    exact (hbad j hj b).not_ge hb)
  simpa only [Nat.cast_one,one_mul] using select_bound
    (Pair.instanceDraw (r k) (auxCount k) (narrow k))
    (fun (_ : Fin 1) x ↦ response (narrow k) (cutoff k) (native k) (publicSamples k) E D
      (slots k (hr k)) (0,Triangle.signal (cutoff k) x.1) t i z y x)
    (fun _ ↦ 0) (B k) (fun _ ↦ hb)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Compose
