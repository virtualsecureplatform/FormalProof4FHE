import FormalProof4FHE.LWE.GSWOneCircularRadixDriftSecurity

/-! # A product of two linear encodings in a single wide equation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OneProduct
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open OuterPacking (values tile scatter)
open RadixDrift (assemble)
open WordPacking (digit)

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "H" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
    width (FreeSet.index k)/3)
local notation "V" => Fin (aux k) → ZMod ((modulus (FreeSet.index k))^(aux k * aux k))
local notation "Z" => Fin ((aux k)*(aux k)) → ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Row" => (Fin (aux k) → ZMod ((modulus (FreeSet.index k))^(aux k * aux k))) ×
  ZMod ((modulus (FreeSet.index k))^(aux k * aux k))
local notation "WideA" => Matrix (Fin (aux k)) (Fin 1)
    (ZMod ((modulus (FreeSet.index k))^(aux k * aux k)))
local notation "WideT" => BatchTranscript (ZMod ((modulus (FreeSet.index k))^(aux k * aux k)))
    (aux k) 1

abbrev Input := Row

def rectangle (s : Ks) : Z := values (-H) s s

def product (s : Ks) : ZMod Q := tile Q (-H) s s

theorem factor (s : Ks) :
    product k s = ((-H).val : ZMod Q) * (scatter p d s : ℕ) * (scatter p 1 s : ℕ) := rfl

theorem assembled (s : Ks) : product k s = assemble Q (rectangle k s) := by
  rw [product,tile,assemble,rectangle,OuterPacking.integer,Nat.cast_mul,Nat.cast_mul]

def layout : Fin n ↪ Fin 1 × Fin L where
  toFun c := (0,finProdFinEquiv (Half.pair c))
  inj' := by
    intro c u he
    obtain ⟨i,j,hij,rfl⟩ := Triangle.covers c
    obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers u
    simp only [Half.pair_rank,Prod.mk.injEq,true_and,EmbeddingLike.apply_eq_iff_eq] at he
    rcases he with ⟨rfl,rfl⟩
    rfl

theorem lookup (s : Ks) (c : Col) :
    digit p (layout k c).2.val (product k s) = Triangle.signal b s c := by
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers c
  change digit p (finProdFinEquiv (Half.pair (Triangle.rank i j hij))).val
    (tile Q (-H) s s) = _
  rw [Half.pair_rank,Triangle.signal_rank,OuterPacking.lookup (dvd_refl Q)]
  cases hi : s i <;> cases hj : s j <;> simp [binaryEmbed,hi,hj]

def extract (x : Row) : Tr := WordPacking.slice p (layout k) (RadixDrift.row x)

def masksOf (x : V) : As := (extract k (x,0)).1

theorem mask_apply (x : V) (i : Fin d) (c : Col) :
    masksOf k x i c = digit p (layout k c).2.val (x i) := rfl

theorem body_apply (x : Row) (c : Col) :
    (extract k x).2 c = digit p (layout k c).2.val x.2 := rfl

def oneMask : (V) ≃ WideA where
  toFun x := Matrix.of fun i _ ↦ x i
  invFun A := fun i ↦ A i 0
  left_inv _ := rfl
  right_inv A := by
    ext i j
    rw [Subsingleton.elim j 0]
    rfl

def oneRow : (Row) ≃ WideT where
  toFun := RadixDrift.row
  invFun X := ((oneMask k).symm X.1,X.2 0)
  left_inv _ := rfl
  right_inv X := Prod.ext ((oneMask k).apply_symm_apply X.1)
    (funext fun j ↦ congrArg X.2 (Subsingleton.elim 0 j))

theorem mask_mean (F : As → ℝ) : (𝔼 x : V, F (masksOf k x)) = 𝔼 A, F A := by
  refine Eq.trans ?_ (WordPacking.masks_average (show Q = p^L * 1 by rw [mul_one]) (layout k) F)
  exact Fintype.expect_equiv (oneMask k) _ _ fun _ ↦ rfl

theorem joint_mean (F : Tr → ℝ) : (𝔼 x : Row, F (extract k x)) = 𝔼 X, F X := by
  refine Eq.trans ?_ (WordPacking.slice_uniform (show Q = p^L * 1 by rw [mul_one]) (layout k) F)
  exact Fintype.expect_equiv (oneRow k) _ _ fun _ ↦ rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.OneProduct
