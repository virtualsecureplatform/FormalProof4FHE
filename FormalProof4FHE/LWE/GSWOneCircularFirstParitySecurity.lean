import FormalProof4FHE.LWE.GSWOneCircularFirstParityGuess

/-! # Guessing a fresh random parity from the triangular table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table signals)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section
variable (k : ℕ)
local notation "J" => FreeSet.index k
local notation "w" => width (FreeSet.index k)
local notation "D" => Fin (aux k)
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "Test" => Table k → ProbComp Bool
local notation "offer" => ViewObserver k
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "E₀" => Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k)
local notation "G" => Bits (aux k) → Table k → ProbComp Bool
local notation "wire" => joint (FreeSet.index k) (aux k) (Nat.choose (aux k) 2)
local notation "Z" => IntervalOrdinary.correction k
local notation "v" => (2:ZMod (modulus (FreeSet.index k)))^
  (width (FreeSet.index k) - width (FreeSet.index k)/3)

noncomputable def bias (D₀ : G) := |success (narrow J) Z D₀ - 1/2|

def Fits (D₀ : G) (a : ℕ) := Mixture wire (Function.uncurry D₀) a

def reader (c : ix) (F : Test) : G := guess (Pi.single c v) F 1

def Only (F : offer) (δ : ℝ) := ∀ (e : E₀) (c : ix), c.val = 0 →
  bias k (reader k c (FirstPair.compiled k e F)) ≤ δ

theorem exact_gap (c : ix) (F : Test) :
    2 * (w:ℝ) * bias k (reader k c F) = FirstPair.gap k c F := by
  have hw : 0 < 2 * (w:ℝ) := by unfold width scale; positivity
  rw [bias,reader,excess,abs_div,abs_of_pos hw,mul_div_cancel₀ _ hw.ne']
  simp only [offset,one_smul]
  rfl

theorem fit (P : Polynomial ℕ) (c : ix) (F : Test) (hf : Mixture (signals k) F (P.eval k)) :
    Fits k (reader k c F) ((FirstMask.budget P).eval k) := by
  obtain ⟨I,hI,p,f,hp,ht,hs,he⟩ := guess_cost (Pi.single c v) hf 1
  exact ⟨I,hI,p,f,hp,ht,fun t ↦ (hs t).budget (FirstMask.bound k P),he⟩

theorem at_most (c : ix) (F : Test) :
    bias k (reader k c F) ≤ FirstPair.gap k c F := by
  have hw : (1:ℝ) ≤ (w:ℝ) := by exact_mod_cast (show 0 < w by unfold width scale; positivity)
  rw [← exact_gap]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)

theorem larger (c : ix) (F : Test) {δ : ℝ} (hb : bias k (reader k c F) ≤ δ) :
    FirstPair.gap k c F ≤ ((Polynomial.eval k (2*(Polynomial.X+1)^2) : ℕ) : ℝ)*δ := by
  rw [← exact_gap]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_one,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (IntervalTriangle.widths k).2.2)
    (by norm_num)) hb (abs_nonneg _) (by positivity)

end

def One := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ k in atTop, 0 ≤ δ k ∧ ∀ F : ViewObserver k,
      Mixture (StoredParity.Circuit.wires k) F (P.eval k) → Only k F (δ k)

def All := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ k in atTop, 0 ≤ δ k ∧ ∀ D : Bits (aux k) → Table k → ProbComp Bool,
      Fits k D (P.eval k) → bias k D ≤ δ k

theorem first_iff : FirstPair.One ↔ One := by
  constructor
  · intro ht P
    obtain ⟨δ,hd,hv⟩ := ht P
    refine ⟨δ,hd,?_⟩
    filter_upwards [hv] with k hk
    exact ⟨hk.1,fun F hf e c hc ↦ (at_most k c _).trans (hk.2 F hf e c hc)⟩
  intro ht P
  obtain ⟨δ,hd,hv⟩ := ht P
  refine ⟨_,scaled (2*(Polynomial.X+1)^2) hd,?_⟩
  filter_upwards [hv] with k hk
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hk.1,
    fun F hf e c hc ↦ larger k c _ (hk.2 F hf e c hc)⟩
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem full_iff (hl : regular) : Full ↔ One := (FirstPair.full_iff hl).trans first_iff

theorem to_first (hs : All) : FirstPair.All := by
  intro P
  obtain ⟨δ,hd,hv⟩ := hs (FirstMask.budget P)
  refine ⟨_,scaled (2*(Polynomial.X+1)^2) hd,?_⟩
  filter_upwards [hv] with k hk
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hk.1,fun F hf c _ ↦
    larger k c F (hk.2 _ (fit k P c F hf))⟩

theorem all (hl : regular) (hs : All) : Full := FirstPair.all hl (to_first hs)

end FormalProof4FHE.LWE.GSWOneCircular.FirstParity
