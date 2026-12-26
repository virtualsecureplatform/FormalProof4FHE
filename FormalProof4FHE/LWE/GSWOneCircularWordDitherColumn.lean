import FormalProof4FHE.LWE.GSWOneCircularWordDitherTable

/-! # From adaptive word queries to the fresh response comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordDither

open Finset
open WordRectangle (Form)

/-! ## Removing the second offset with interval noise -/

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open BoundedMoment
open Extrapolate (score)
open NativeBias (uniform_average iid_average independentMean)
open LeftoverHash (binarySubsetSum)
open NativePublic (run bump)
open NativeParity (accept)
open HelperEntropy (exchange)
open NativeWord (bottom base perturbed table table_eq column same_mean Accurate)

variable {n m u q h : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
variable [NeZero q]

theorem run_shift (χ : ProbComp Q) (s : K) (R Z : Raw) (F : Test) :
    run χ s R (NativePublic.shift Z F) = run χ s (R+Z) F := by
  simp only [run,NativePublic.shift,add_assoc]

variable (R t : ℕ) {B : ℕ}
local notation "µ" => UniformInterval.sample q R t
local notation "cost" => Reduction.loss m R t B

theorem one_shift (hb : 2^h ≤ B) (s : K) (j : Pos) (F : Test) (x y : Q) :
    |run µ s (bump j (bottom h x)) F -
      run µ s (bump j (bottom h x - bottom h y)) F| ≤ cost := by
  have he := NativeWord.flood R t h hb s j
    (NativePublic.shift (bump j (bottom h x - bottom h y)) F) y
  have ha : bump j (bottom h y) + bump j (bottom h x - bottom h y) =
      (bump j (bottom h x) : Raw) := by
    simp only [bump,Prod.mk_add_mk,zero_add,← Pi.single_add,add_sub_cancel]
  rw [run_shift,run_shift,ha,zero_add] at he
  exact he

theorem perturbed_near (hb : 2^h ≤ B) (s : K) (j : Pos) (e : Sel)
    (hs : ∀ i, s (e i) = true) (F : Test) :
    |perturbed µ h s j e F -
      𝔼 x, 𝔼 y, run µ s (bump j (bottom h x - bottom h y)) F| ≤ cost := by
  rw [NativeWord.perturbed_eq µ h s j e hs]
  refine uniform_average _ _ fun x ↦ ?_
  conv_lhs =>
    arg 1
    lhs
    rw [← Finset.expect_const (ι := Q) Finset.univ_nonempty
      (run µ s (bump j (bottom h x)) F)]
  exact uniform_average _ _ (one_shift R t hb s j F x)

end

/-! ## A word protocol meets the one-column condition for the stored-key hybrid -/

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open BoundedMoment
open Extrapolate (score)
open NativeBias (uniform_average iid_average independentMean)
open LeftoverHash (binarySubsetSum)
open NativePublic (run bump)
open NativeParity (accept)
open HelperEntropy (exchange)
open NativeWord (bottom base perturbed table table_eq column same_mean Accurate)

variable {n m u q r b k w h l a : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
local notation "Rows" => Fin u → ZMod q
local notation "Fee" => (1/2:ℝ)^k
variable [NeZero q]

/-- The dimension u here counts selected mask words whose secret bits are one. -/
def Ready (w h u b k : ℕ) :=
  0 < h ∧ h ≤ w ∧ ∃ a l r : ℕ, 4*2^a ≤ l ∧ l ≤ 2^h ∧
    r + 8*l^2*(w-h+k+1) ≤ u ∧ b+(w-h+k+1) ≤ a*r

def addWords (j : Pos) (e : Sel) (X : Raw) (T : Rows) : Raw :=
  X + (column e j T (fun _ ↦ true),0)

/-- Arbitrarily fix every other word, including all responses.
Only the queried entries of the mask column vary. -/
def Local (b : ℕ) (j : Pos) (e : Sel) (F : Test) :=
  ∀ X, Form (2^b) (fun T ↦ accept F (addWords j e X T))

omit [NeZero q] in
theorem Local.raw_form {j : Pos} {e : Sel} {F : Test} (hf : Local b j e F)
    (Z : Raw) (s : K) (A : Mask) (v : Body) (z : Q) :
    Form (2^b) (raw s j e (NativePublic.shift Z F) A v z) := by
  let X := (A,binaryEmbed s ᵥ* A + v)
  have he : raw s j e (NativePublic.shift Z F) A v z =
      (fun T ↦ accept F (addWords j e (X + bump j z + Z) T)) := by
    funext T
    have ha : (A + column e j T (fun _ ↦ true),binaryEmbed s ᵥ* A + v) =
        X + (column e j T (fun _ ↦ true),0) := by simp [X]
    simp only [raw,table,ha,accept,NativePublic.shift,addWords]
    rw [add_right_comm X _ (bump j z),add_right_comm _ _ Z]
  exact he.symm ▸ hf _

variable (R t : ℕ) {B : ℕ}
local notation "µ" => UniformInterval.sample q R t
local notation "cost" => Reduction.loss m R t B

theorem accurate (hq : q = 2^w) (hb : 2^h ≤ B) (hr : Ready w h u b k)
    (s : K) (j : Pos) (e : Sel) (hs : ∀ i, s (e i) = true) (F : Test)
    (hf : Local b j e F) : Accurate µ (h-1) (cost + Fee) s j e F := by
  obtain ⟨hp,hh,a,l,r,hl,ho,hn,hc⟩ := hr
  intro Z
  rw [Nat.sub_add_cancel hp]
  refine (abs_sub_le _ _ _).trans (add_le_add (perturbed_near R t hb s j e hs _) ?_)
  exact transfer µ s j e hs _ _ fun A v ↦
    finite hq hh hl ho hn hc _ (hf.raw_form Z s A v)

end

end FormalProof4FHE.LWE.GSWOneCircular.WordDither
