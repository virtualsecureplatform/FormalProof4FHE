import FormalProof4FHE.LWE.GSWOneCircularNativeColumnFamily

/-! # Ordinary binary LWE at the smaller index with selected translations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeTable
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open Recycle (rows encode mix recycle pack)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open NativeTriangle (DimFamily dim)
open NativeColumn (Tests Inputs chosen)

/-! ## An ordinary challenge at the assumed binary LWE parameters -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
variable (k : ℕ)
local notation "idx" => atRoot k
local notation "N" => dimension k
local notation "d" => dimension (atRoot k)
local notation "ok" => atRoot k ≤ k
local notation "offer" => ViewObserver k

local notation "wires" => NativeColumn.Inputs k (dimension (atRoot k))

theorem room (i : ℕ) : (dimension i).choose 2 ≤ count i := by
  apply le_trans (Nat.choose_le_pow _ _)
  unfold count
  rw [← rowPolynomial_eval]
  simp only [rowPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
  rw [← dim_formula]
  apply le_trans _ (Nat.le_add_left _ _)
  rw [pow_two]
  apply Nat.mul_le_mul_left
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem lower (hk : ok) : dim k ≤ d := by
  rw [NativeTriangle.dim_eq k hk,dim_formula]
  have h₁ := square_bound k
  have h₂ : (idx+1)^2 ≤ (idx+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold scale
  nlinarith

theorem upper (hk : ok) : d ≤ N := by
  rw [dim_formula,dim_formula]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hk) _)

/-- The minimum is only needed at the finitely many small indices. -/
def root : DimFamily where
  len i := min (dimension i) (dimension (atRoot i))
  upper _ := min_le_left _ _
  lower i hi := le_min (min_le_left _ _) (lower i hi)

theorem root_eq (hk : ok) : root.len k = d := min_eq_right (upper k hk)

noncomputable def test (D : offer) : Tests k (root.len k) :=
  chosen k (NativeTriangle.observer root k D)

theorem circular_iff (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (NativeColumn.gap i (test i (D i)))) :=
  NativeColumn.circular_iff root hl

noncomputable def budget (P : Polynomial ℕ) := NativeColumn.budget (NativeTriangle.budget P)

theorem efficient (hk : ok) (P : Polynomial ℕ) (D : offer)
    (hd : Mixture (StoredParity.Circuit.wires k) D (P.eval k))
    (c : Triangle.Index (root.len k)) :
    Mixture (Inputs k (root.len k)) (test k D c) ((budget P).eval k) :=
  NativeColumn.efficient k hk (root.upper k) _ _
    (NativeTriangle.efficient root k hk P _ hd) c

end

/-! ## Comparing a fresh response with a uniform response -/

section

variable {n q : ℕ} [NeZero q]
local notation "N" => n.choose 2
local notation "Pos" => Triangle.Index n
local notation "Keys" => Bits n
local notation "Q" => ZMod q
local notation "Mask" => Recycle.Table (Recycle.Vec q n) (n.choose 2)
local notation "Vector" => Recycle.Vec q n
local notation "Tri" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "Test" => BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool

local notation "fixed" => Tangent.Twin.fixed
local notation "W" m:arg => BatchTranscript (ZMod q) n m
open NativeColumn (change hide shifted)

def readFirst {m : ℕ} (h : N ≤ m) (Z : Tri) (F : Test) : W m → ProbComp Bool :=
  fun X ↦ F (firstCols h X + Z)

theorem read_score {m : ℕ} (h : N ≤ m) (χ : ProbComp Q) (s : Keys) (Z : Tri) (F : Test) :
    score (fixed χ m s) (readFirst h Z F) = score (fixed χ N s) (shifted F Z) :=
  congrArg ENNReal.toReal (evalDist_ext_iff.mp (prefix_law χ s h (shifted F Z)) true)

omit [NeZero q] in
theorem read_size {m w r : ℕ} (h : N ≤ m) (hq : q = 2^w)
    (Z : Tri) (F : Test) (hf : Mixture (batch q n N w) F r) :
    Mixture (batch q n m w) (readFirst h Z F) ((n+1)*N*w*adder w + r) := by
  have he := IntervalCover.Circuit.randomized (pure () : ProbComp Unit)
    (fun _ ↦ select (Fin.castLE h) Z) F (fun _ ↦ bundle (selected_size hq _ _)) hf
  simp only [LawfulMonad.pure_bind] at he
  exact he

omit [NeZero q] in
theorem proj_add {m : ℕ} (h : N ≤ m) (X : W m) (c : Pos) (u : Q) :
    firstCols h (X + (0,Pi.single (Fin.castLE h c) u)) =
      firstCols h X + change c 0 u := by
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · ext r j
    change X.1 r (Fin.castLE h j) + 0 =
      X.1 r (Fin.castLE h j) + (Pi.single c (0 : Vector) : Mask) j r
    simp
  by_cases hi : i = c
  · subst i
    simp [change,firstCols]
  have he := (Fin.castLE_injective h).ne hi
  simp [change,firstCols,hi,he]

theorem uniform_score {m : ℕ} (h : N ≤ m) (Z : Tri) (F : Test) (c : Pos) (u : Q) :
    score ($ᵗ W m) (readFirst h (Z + change c 0 u) F) =
      score ($ᵗ W m) (readFirst h Z F) := by
  simp only [score,readFirst,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (Equiv.addRight ((0,Pi.single (Fin.castLE h c) u) : W m)) _ _
    (fun X ↦ ?_)
  simp only [Equiv.coe_addRight,proj_add,add_assoc,add_comm Z]

noncomputable def bias (χ : ProbComp Q) (c : Pos) (Z : Tri) (F : Test) (s : Keys) :=
  score (fixed χ N s) (shifted F Z) - score (fixed χ N s) (shifted (hide c F) Z)

theorem bias_eq {m : ℕ} (h : N ≤ m) (χ : ProbComp Q) (c : Pos)
    (Z : Tri) (F : Test) (s : Keys) :
    bias χ c Z F s = 𝔼 u : Q, (score (fixed χ m s) (readFirst h Z F) -
      score (fixed χ m s) (readFirst h (Z + change c 0 u) F)) := by
  simp only [read_score,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  simp only [bias,score,NativeColumn.shifted,hide,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    add_assoc,HelperEntropy.exchange]

end

/-! ## Uniform control for a list of auxiliary translations -/

section

variable {n q : ℕ} [NeZero q]
local notation "N" => n.choose 2
local notation "Tri" => BatchTranscript (ZMod q) n (n.choose 2)

local notation "fixed" => Tangent.Twin.fixed
local notation "W" m:arg => BatchTranscript (ZMod q) n m
open NativeColumn (change hide shifted)

variable {m w r : ℕ}
variable (χ : ProbComp (ZMod q)) (c : Triangle.Index n)
variable {L : Type} (z : Bits n → L)
variable (Z : L → BatchTranscript (ZMod q) n (n.choose 2))
variable (F : L → BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool)
local notation "gate" => (n+1)*N*w*adder w + r
local notation "Base" => batch q n m w
local notation "small" => batch q n (n.choose 2) w

theorem list_bound (h : n.choose 2 ≤ m) (hq : q = 2^w) (hf : ∀ l, Mixture small (F l) r) {ε : ℝ}
    (he : ∀ G : L → (W m) → ProbComp Bool, (∀ l, Mixture Base (G l) gate) →
      (𝔼 s, |score (fixed χ m s) (G (z s)) - score ($ᵗ W m) (G (z s))|) ≤ ε) :
    (𝔼 s, |bias χ c (Z (z s)) (F (z s)) s|) ≤ ε + ε := by
  simp only [bias_eq h]
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_
  have ha (Y : L → Tri) := he (fun l ↦ readFirst h (Y l) (F l))
    (fun l ↦ read_size h hq _ _ (hf l))
  refine le_trans ?_ (add_le_add (ha Z) (ha (fun l ↦ Z l + change c 0 u)))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [uniform_score]
  refine (abs_sub_le _ (score ($ᵗ W m) (readFirst h (Z (z s)) (F (z s)))) _).trans_eq ?_
  rw [abs_sub_comm _ (score (fixed χ m s) (readFirst h (Z (z s) + change c 0 u) (F (z s))))]

end

/-! ## An ordinary challenge with a short secret label -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
variable (k : ℕ)
local notation "idx" => atRoot k
local notation "w" => width (atRoot k)
local notation "d" => dimension (atRoot k)

local notation "t" => Nat.choose (dimension (atRoot k)) 2

abbrev Table (i n : ℕ) := BatchTranscript (ZMod (modulus (atRoot i))) n (n.choose 2)

def Safe (n r l : ℕ) (ε : ℝ) :=
  ∀ (c : Triangle.Index n) (L : Type) [Fintype L], Fintype.card L ≤ l →
    ∀ (z : Bits n → L) (Z : L → Table k n) (F : L → Table k n → ProbComp Bool),
      (∀ y, Mixture (Inputs k n) (F y) r) →
      (𝔼 s, |bias (narrow idx) c (Z (z s)) (F (z s)) s|) ≤ ε

noncomputable def rescale (P : Polynomial ℕ) := P.comp (Polynomial.X^2)

theorem rescale_bound (P : Polynomial ℕ) :
    P.eval k ≤ (rescale P).eval idx := by
  rw [rescale,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
  exact poly_mono P (by have := square_bound k; omega)

theorem gate_bound (P : Polynomial ℕ) :
    (d+1)*t*w*adder w + P.eval k ≤ (NativeColumn.budget (rescale P)).eval idx := by
  have he : (NativeColumn.budget (rescale P)).eval idx =
      (d+1)*d^2*w*adder w + (rescale P).eval idx := by
    simp only [NativeColumn.budget,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
    rfl
  rw [he]
  have h₁ := Nat.choose_le_pow d 2
  have h₂ := rescale_bound k P
  gcongr

theorem secure (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Safe i (root.len i) (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨δ,hd,h⟩ := NativePad.short_secure hl (NativeColumn.budget (rescale P)) (rescale J)
  have hs := index_negligible hd
  refine ⟨fun i ↦ δ (atRoot i) + δ (atRoot i),negligible_ofReal_add hs hs,?_⟩
  filter_upwards [smaller] with i hi
  rw [root_eq i hi]
  intro c L inst hj z Z F hf
  apply list_bound (narrow (atRoot i)) c z Z F (room (atRoot i))
    (show modulus (atRoot i) = 2^width (atRoot i) by unfold modulus; rfl) hf
  intro G hg
  apply h _ L (hj.trans (rescale_bound i J)) z G
  intro y
  obtain ⟨I,hI,u,f,hu,ht,hf',he⟩ := hg y
  exact ⟨I,hI,u,f,hu,ht,fun x ↦ (hf' x).budget (gate_bound i P),he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTable
