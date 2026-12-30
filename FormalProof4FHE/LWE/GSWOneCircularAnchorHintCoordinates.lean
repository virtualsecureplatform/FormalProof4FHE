import FormalProof4FHE.LWE.GSWOneCircularVertexGroupsSecurity

/-! # One independent absolute bit beside the relative hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AnchorHint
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
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (hint cut)
open SignedError (symmetric)

open SingleHint (answer hidden)
open VertexMessage (flip)

/-! ## One absolute bit and the remaining relative coordinates -/

section
variable (k : ℕ)
local notation "d" => aux k
local notation "I" => Fin (aux k)
local notation "Ks" => Bits (aux k)
local notation "qF" => (fun _ : Fin (aux k) ↦ false)

abbrev Code (i : I) := {h : Ks // h i = false}

variable (i : Fin (aux k))

instance : Nonempty (Code k i) := ⟨⟨qF,rfl⟩⟩

def encode (h : Ks) : Code k i := ⟨fun j ↦ h j ^^ h i,by simp⟩

def coordinates : (Ks) ≃ Code k i × Bool where
  toFun h := (encode k i h,h i)
  invFun p j := p.1.val j ^^ p.2
  left_inv h := by funext j; simp [encode]
  right_inv p := by
    obtain ⟨⟨h,hh⟩,b⟩ := p
    apply Prod.ext
    · apply Subtype.ext
      funext j
      simp [encode,hh]
    simp [hh]

theorem count : Fintype.card (Code k i) = 2^(d-1) := by
  have hc := Fintype.card_congr (coordinates k i)
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod] at hc
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [← hc,← pow_succ,Nat.sub_add_cancel (by have := i.isLt; omega)]

theorem unchanged (h : Ks) : cut k (encode k i h).val = cut k h := by
  funext c
  simp only [cut,encode]
  cases h i <;> cases h (Half.pair c).1 <;> cases h (Half.pair c).2 <;> rfl

theorem uniform (f : Code k i → Bool → ℝ) :
    (𝔼 h, f (encode k i h) (h i)) = 𝔼 a, 𝔼 b, f a b := by
  rw [← NativePad.avg_prod (f := fun p : Code k i × Bool ↦ f p.1 p.2)]
  exact Fintype.expect_equiv (coordinates k i) _ _ (fun _ ↦ rfl)

theorem codes (f : Code k i → ℝ) : (𝔼 h, f (encode k i h)) = 𝔼 a, f a := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using uniform k i (fun a _ ↦ f a)

end

/-! ## Perfect privacy of the absolute reference at every secret -/

section
variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "Test" => Table k → ProbComp Bool
local notation "sym" => symmetric (narrow (FreeSet.index k))

variable (i : Fin (aux k))
local notation "CodeAt" => Code k i
local notation "Reader" => Code k i → Table k → ProbComp Bool

def check (D : Reader) (h : Ks) : Test := HintVote.orient (h i) (D (encode k i h))

theorem given_secret (s : Ks) (D : Reader) (μ : Rows → ProbComp Tr) :
    (𝔼 x, score (μ (cut k x)) (check k i D (flip k s x))) = 1/2 := by
  have he : (𝔼 x, score (μ (cut k x)) (check k i D (flip k s x))) =
      𝔼 h, score (μ (cut k (flip k s h))) (check k i D h) :=
    Fintype.expect_equiv (flip k s) _ _ fun x ↦ by
      rw [show flip k s (flip k s x) = x from (flip k s).left_inv x]
  rw [he]
  let f (a : CodeAt) (b : Bool) :=
    score (μ (hint k s (cut k a.val))) (HintVote.orient b (D a))
  have hh (h : Ks) : score (μ (cut k (flip k s h))) (check k i D h) =
      f (encode k i h) (h i) := by
    simp only [f,check,VertexPad.linear,unchanged]
  rw [show (𝔼 h, score (μ (cut k (flip k s h))) (check k i D h)) =
    𝔼 h, f (encode k i h) (h i) from Finset.expect_congr rfl fun h _ ↦ hh h,uniform]
  have hw (a : CodeAt) : (𝔼 b, f a b) = 1/2 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
    simp only [f,HintVote.decision,HintVote.direct,↓reduceIte,Bool.false_eq_true,Nat.cast_ofNat]
    ring
  simp only [hw,Finset.expect_const Finset.univ_nonempty]

theorem perfect (D : Reader) : VertexPad.real k (check k i D) = 1/2 := by
  have hh (s : Ks) : (𝔼 x, answer k s (cut k x) (check k i D (flip k s x))) = 1/2 := by
    let μ : (Rows) → ProbComp Tr := fun t ↦
      (fun X ↦ X + hidden k t) <$> Tangent.Twin.fixed sym n s
    simpa only [μ,answer,score,map_eq_bind_pure_comp,bind_assoc,Function.comp_apply,
      LawfulMonad.pure_bind] using given_secret k i s D μ
  simp only [VertexPad.real,hh,Finset.expect_const Finset.univ_nonempty]

end

end FormalProof4FHE.LWE.GSWOneCircular.AnchorHint
