import FormalProof4FHE.LWE.GSWOneCircularCoveredHintComparison

/-! # Transporting conditional comparisons along the high masks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CoveredHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open PrecisionGates (twoWidths twoWidths_fits)
open AlternatingHint (hint answer)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open GSWQuadraticPreimage (splitEquiv)

open AnchoredHint (attachOne deltaAtKey layout nativeRange free lifted)
open NativeBlock (Apart Consistent)
open Mini.Remix (index_negligible)

/-! ## Translations with identical inner products give the same observations -/

section

variable {p d : ℕ} [NeZero p]
local notation "I" => Fin d
local notation "C" => Triangle.Index d
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "Box" => Triangle.Index d → Matrix (Fin d) (Fin d) (ZMod p)
local notation "Test" => BatchTranscript (ZMod p) d (d.choose 2) ×
  BatchTranscript (ZMod p) d (d.choose 2) → ProbComp Bool

def onRight (Z : Mask) (F : Test) : Test :=
  fun X ↦ F (X.1,(X.2.1 + rows Z,X.2.2))

def column (u : I) (V : Mask) : Box :=
  fun c ↦ of fun i j ↦ if j = u then V c i else 0

omit [NeZero p] in
theorem direct (s : Bits d) (u : I) (hu : s u = true) (V : Mask) (c : C) :
    (column u V c) *ᵥ (bits s) = V c := by
  funext i
  simp only [mulVec,dotProduct,column,of_apply,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  simp [binaryEmbed,hu]

omit [NeZero p] in
theorem mirror (s : Bits d) (u : I) (V : Mask) (hv : (bits s) ᵥ* rows V = 0) (c : C) :
    (column u V c)ᵀ *ᵥ (bits s) = 0 := by
  rw [mulVec_transpose]
  funext i
  by_cases h : i = u
  · have hx := congrFun hv c
    simpa only [vecMul,dotProduct,column,of_apply,ite_eq_left h] using! hx
  simp [vecMul,dotProduct,column,h]

omit [NeZero p] in
theorem shifted (a : ℕ) (s : Bits d) (u : I) (hu : s u = true)
    (R : Box) (e : Mask) (F : Test) (Y : Tri)
    (Z W : Mask) (hz : (bits s) ᵥ* rows Z = (bits s) ᵥ* rows W) :
    onRight Z F (Y,hint a (fun _ ↦ false) R s e false) =
      onRight W F (Y,hint a (fun _ ↦ false) (R + column u (Z-W)) s e false) := by
  have hv : (bits s) ᵥ* rows (Z-W) = 0 := by
    rw [show rows (Z-W) = rows Z - rows W by ext; rfl,vecMul_sub,hz,sub_self]
  have he : rows (answer a (fun _ ↦ false) R s e false) + rows Z =
      rows (answer a (fun _ ↦ false) (R + column u (Z-W)) s e false) + rows W := by
    ext i c
    change answer a (fun _ ↦ false) R s e false c i + Z c i =
      answer a (fun _ ↦ false) (R + column u (Z-W)) s e false c i + W c i
    simp only [answer,AlternatingHint.matrix,Bool.false_eq_true,ite_false,add_zero,
      Pi.add_apply,transpose_add,add_sub_add_comm,add_mulVec,sub_mulVec,direct s u hu,
      mirror s u _ hv,sub_zero,Pi.sub_apply]
    abel
  simp only [onRight,AlternatingHint.hint,he]

end

section

variable (m : DimFamily) (k : ℕ)
local notation "Ks" => Bits (m.len k)
local notation "Mask" => TableSeed.Masks m k
local notation "base" s:arg t:arg => AlternatingHint.fixed m k s false t
local notation "test" => NativeTriangle.Table m k × NativeTriangle.Table m k → ProbComp Bool

theorem transport (s : Ks) (u : Fin (m.len k)) (hu : s u = true)
    (Z W : Mask) (hz : binaryEmbed s ᵥ* rows Z = binaryEmbed s ᵥ* rows W)
    (t : Bool) (F : test) :
    score (base s t) (onRight Z F) = score (base s t) (onRight W F) := by
  rw [AnchoredHint.common,AnchoredHint.common]
  refine Fintype.expect_equiv (Equiv.addRight (column u (Z-W))) _ _ fun R ↦ ?_
  refine Finset.expect_congr rfl fun e _ ↦ ?_
  simp_rw [shifted _ s u hu R _ F _ Z W hz]
  rfl

end

/-! ## The gate cost of adding an arbitrary fixed offset -/

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Tangent.Clique.Direct.Flip.Original (size size_eq)
section

variable {p d : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "I" => Fin d
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Test" => BatchTranscript (ZMod p) d (d.choose 2) ×
  BatchTranscript (ZMod p) d (d.choose 2) → ProbComp Bool
variable {w : ℕ}
local notation "N" => Nat.choose d 2
local notation "wire" => batch p d (Nat.choose d 2) w
local notation "pair" => NativeCoupled.joint (batch p d (Nat.choose d 2) w)

omit [NeZero p] in
theorem translate (hp : p = 2^w) (Z : Mask) (F : Test) {r : ℕ}
    (hf : Mixture pair F r) :
    Mixture pair (onRight Z F) ((d+1)*N*w*adder w + r) := by
  let H := fun X : Tri ↦ (X.1 + rows Z,X.2)
  have h : BatchSize wire w H (adder w) := by
    constructor
    · exact fun i c ↦ (plus hp (input.mask i c) (constant (Z c i))).budget (by omega)
    exact fun c ↦ (input.body c).budget (Nat.zero_le _)
  have h₁ : Builds pair (pull Prod.fst wire) 0 := Builds.wires Set.subset_union_left
  have h₂ : Builds pair (pull Prod.snd wire) 0 := Builds.wires Set.subset_union_right
  have h₃ := h₂.series ((bundle h).subst Prod.snd)
  rw [zero_add] at h₃
  have h₄ := NativeCoupled.pair Prod.fst (fun X : Tri × Tri ↦ H X.2) h₁
    (show Builds pair (pull (fun X : Tri × Tri ↦ H X.2) wire) _ by
      simpa only [pull,Set.image_image,Function.comp_def] using h₃)
  rw [zero_add] at h₄
  exact NativeCoupled.compose _ h₄ hf

end

section

variable (k : ℕ)
local notation "idx" => atRoot k
local notation "Test" => NativeTriangle.Table (layout nativeRange) k ×
  NativeTriangle.Table (layout nativeRange) k → ProbComp Bool
local notation "Wire" => SplitSeed.signals (layout nativeRange) k
local notation "V" => TableSeed.Masks (layout nativeRange) k

noncomputable def budget (P : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  (size+1)*size^2*w*(w*(4*w+2)) + P

theorem cost (hk : idx ≤ k) (P : Polynomial ℕ) (Z : V) (F : Test)
    (hf : Mixture Wire F (P.eval k)) :
    Mixture Wire (onRight Z F) ((budget P).eval k) := by
  obtain ⟨I,hI,p,g,hg,ht,hf',he⟩ :=
    translate (show modulus idx = 2 ^ width idx by unfold modulus; rfl) Z F hf
  refine ⟨I,hI,p,g,hg,ht,fun t ↦ (hf' t).budget ?_,he⟩
  have hd := (layout nativeRange).upper k
  have hn := (Nat.choose_le_pow ((layout nativeRange).len k) 2).trans (Nat.pow_le_pow_left hd _)
  have hw : width idx ≤ (k+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2
  simp only [budget,adder,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq]
  gcongr

end

end

/-! ## Combining observers and translations on each cell -/

section

variable {n : ℕ} {V : Type}
local notation "Keys" => Bits n
variable (U : Bits n → Finset (Fin n))

theorem together {Z : Type} {r : ℕ} {F : Keys → V} {G : Keys → Z}
    (hf : Few U F r) (hg : ∀ s t, Apart (U s) s t → G t = G s) :
    Few U (fun s ↦ (G s,F s)) r := by
  intro s
  obtain ⟨A,ha,hh⟩ := hf s
  let good := fun u ↦ ∃ v, Apart (U s) s v ∧ F v = F u
  let f := fun u ↦ if h : good u then h.choose else s
  refine ⟨A.image f,Finset.card_image_le.trans ha,fun t ht ↦ ?_⟩
  obtain ⟨u,hu,he⟩ := hh t ht
  have h : good u := ⟨t,ht,he⟩
  refine ⟨f u,Finset.mem_image_of_mem _ hu,?_⟩
  dsimp only [f]
  rw [dite_eq_left h]
  exact Prod.ext ((hg _ _ ht).trans (hg _ _ h.choose_spec.1).symm)
    (he.trans h.choose_spec.2.symm)

end

section

variable (k : ℕ)
local notation "idx" => atRoot k
local notation "d" => free nativeRange k
local notation "Ks" => Bits (free nativeRange k)
local notation "Test" => NativeTriangle.Table (layout nativeRange) k ×
  NativeTriangle.Table (layout nativeRange) k → ProbComp Bool
local notation "Wire" => SplitSeed.signals (layout nativeRange) k
local notation "x" s:arg => lifted nativeRange k s
local notation "fixed" s:arg tag:arg t:arg =>
  AlternatingHint.fixed (layout nativeRange) k (lifted nativeRange k s) tag t
local notation "cells" => Bits (free nativeRange k) → Finset (Fin (free nativeRange k))
local notation "all" => Bits (free nativeRange k) → NativeTriangle.Table (layout nativeRange) k ×
  NativeTriangle.Table (layout nativeRange) k → ProbComp Bool
local notation "V" => TableSeed.Masks (layout nativeRange) k

noncomputable def change (s : Ks) (Z : V) (F : Test) : ℝ :=
  score (fixed s false true) (onRight Z F) - score (fixed s false false) (onRight Z F)

theorem replace (s : Ks) (Z W : V) (F : Test)
    (he : binaryEmbed (x s) ᵥ* rows Z = binaryEmbed (x s) ᵥ* rows W) :
    change k s Z F = change k s W F := by
  have h := transport (layout nativeRange) k (x s) (0 : Fin (d+1))
    (show (x s) (0 : Fin (d+1)) = true by simp [lifted,attachOne]) Z W he
  rw [change,change,h true,h false]

theorem modeled {P : Polynomial ℕ} {j : ℕ} {ε : ℝ} (hk : idx ≤ k)
    (hs : Supports k ((budget P).eval k) j ε)
    (U : cells) (hu : Consistent U) (ht : ∀ s, twoWidths idx ≤ (U s).card)
    (Z W : Ks → V) (F : all) (hw : Few U (fun s ↦ (W s,F s)) j)
    (hd : ∀ s, Mixture Wire (F s) (P.eval k))
    (he : ∀ s, binaryEmbed (x s) ᵥ* rows (Z s) = binaryEmbed (x s) ᵥ* rows (W s)) :
    (𝔼 s, |change k s (Z s) (F s)|) ≤ ε := by
  simp_rw [fun s ↦ replace k s _ _ (F s) (he s)]
  exact hs U hu ht (fun s ↦ onRight (W s) (F s))
    (compose U hw (fun p ↦ onRight p.1 p.2)) (fun s ↦ cost k hk P _ _ (hd s))

end

end FormalProof4FHE.LWE.GSWOneCircular.CoveredHint
