import FormalProof4FHE.LWE.GSWOneCircularLevelGateSecurity

/-! # Full stored security from variation of a mean phase -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelSpread
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open IntervalCover (noise)
open FreeSet (aux)
open ActiveSet (Full)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

open OnePairPhase (Cost)

open BinaryGate (bits encrypt)

open LevelGate (odd signal energy)

/-! ## Selecting four messages by averaging over translations -/

section
variable {A : Type} [Fintype A] [AddCommGroup A]

noncomputable def spread (f : A → ℝ) := 𝔼 x, 𝔼 y, |f y - f x|

noncomputable def four (h : ℝ) (f g : A → ℝ) (x y a : A) :=
  h * (f y + f a - f x - f (a + (y - x))) -
    (g x + g y + g a + g (a + (y - x)))

theorem best (f : A → ℝ) : ∃ x, (𝔼 y, f y) ≤ f x := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨x,(Finset.expect_le_expect fun i hi ↦ hx i hi).trans_eq
    (Finset.expect_const Finset.univ_nonempty _)⟩

theorem fixed (h : ℝ) (f g : A → ℝ) (x y : A) :
    (𝔼 a, four h f g x y a) = h * (f y - f x) - (g x + g y + 2 * 𝔼 a, g a) := by
  have hu (F : A → ℝ) : (𝔼 a, F (a + (y-x))) = 𝔼 a, F a :=
    Fintype.expect_equiv (Equiv.addRight (y-x)) _ _ (fun _ ↦ rfl)
  simp only [four,Finset.expect_sub_distrib,← Finset.mul_expect,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty,hu]
  ring

theorem ordered (h : ℝ) (f g : A → ℝ) :
    ∃ x y, h * spread f - 4 * (𝔼 a, g a) ≤
      h * (f y - f x) - (g x + g y + 2 * 𝔼 a, g a) := by
  let F (x y : A) := h * |f y - f x| - (g x + g y + 2 * 𝔼 a, g a)
  have he : (𝔼 x, 𝔼 y, F x y) = h * spread f - 4 * (𝔼 a, g a) := by
    simp only [F,spread,Finset.expect_sub_distrib,← Finset.mul_expect,
      Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
    ring
  obtain ⟨x,hx⟩ := best fun x ↦ 𝔼 y, F x y
  obtain ⟨y,hy⟩ := best (F x)
  have hb := hx.trans hy
  rw [← he]
  unfold F at hb
  rcases le_total (f x) (f y) with hxy|hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hb
    exact ⟨x,y,hb⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub,add_comm (g x) (g y)] at hb
  exact ⟨y,x,hb⟩

theorem select (h : ℝ) (f g : A → ℝ) :
    ∃ x y a, h * spread f - 4 * (𝔼 i, g i) ≤ four h f g x y a := by
  obtain ⟨x,y,hxy⟩ := ordered h f g
  obtain ⟨a,ha⟩ := best (four h f g x y)
  rw [fixed] at ha
  exact ⟨x,y,a,hxy.trans ha⟩

end

/-! ## Encoding four points with two independent bits -/

section
variable (k z m : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "Pair" => Bool × Bool
variable {A : Type} [AddCommGroup A]
local notation "Curve" => Bits (aux k) → A → IntervalTriangle.Table k → ℤ
local notation "Line" => A →+ Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))

def corners (x y a : A) (b : Pair) :=
  if b.1 then (if b.2 then a+(y-x) else y) else (if b.2 then a else x)

def code (u : Ys) (D : Line) (x y a : A) (b : Pair) := u + D (corners x y a b)

theorem linear (u : Ys) (D : Line) (x y a : A) :
    BinaryGate.Linear k (code k u D x y a) := by
  intro c
  simp only [BinaryGate.cross,code,corners,↓reduceIte,Bool.false_eq_true,map_add,map_sub,
    Pi.add_apply,Pi.sub_apply]
  abel

def add (t : Ys) (X : Tr) : Tr := (X.1,X.2 + t)

noncomputable def mean (u : Ys) (D : Line) (f : Curve) (a : A) :=
  𝔼 s : Ks, expectation (fresh s) fun X ↦ (f s a (add k (u + D a) X) : ℝ)

noncomputable def square (u : Ys) (D : Line) (f : Curve) (a : A) :=
  𝔼 s : Ks, expectation (fresh s) fun X ↦ (f s a (add k (u + D a) X) : ℝ)^2

def restrict (f : Curve) (x y a : A) (s : Ks) (b : Pair) := f s (corners x y a b)

theorem bools (G : Pair → ℝ) :
    4 * (𝔼 b, G b) = G (false,false) + G (false,true) + G (true,false) + G (true,true) := by
  rw [NativePad.avg_prod]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  ring

theorem coefficient (u : Ys) (D : Line) (f : Curve) (x y a : A) :
    4 * signal k (code k u D x y a) (restrict k f x y a) =
      mean k u D f y + mean k u D f a - mean k u D f x - mean k u D f (a+(y-x)) := by
  rw [signal,LevelGate.experiment,Finset.expect_comm,bools]
  simp only [LevelAmplitude.sign,odd,Bool.false_xor,Bool.true_xor,Bool.not_false,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_one,
    expectation_const_mul,← Finset.mul_expect]
  simp only [mean,restrict,code,add,encrypt,corners,Bool.false_eq_true,↓reduceIte]
  ring

theorem cost_eq (u : Ys) (D : Line) (f : Curve) (x y a : A) :
    4 * energy k (code k u D x y a) (restrict k f x y a) =
      square k u D f x + square k u D f y + square k u D f a + square k u D f (a+(y-x)) := by
  rw [energy,LevelGate.experiment,Finset.expect_comm,bools]
  simp only [square,restrict,code,add,encrypt,corners,Bool.false_eq_true,↓reduceIte]
  ring

end

/-! ## Variation of the mean at a uniform plaintext suffices -/

section
variable (k z m : ℕ)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)

variable {A : Type} [Fintype A] [AddCommGroup A]
local notation "Curve" => Bits (aux k) → A → IntervalTriangle.Table k → ℤ
local notation "Line" => A →+ Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))

noncomputable def gain (u : Ys) (D : Line) (f : Curve) :=
  (h₀/2) * spread (mean k u D f) - 𝔼 a, square k u D f a

theorem compare (u : Ys) (D : Line) (f : Curve) :
    ∃ x y a, gain k z u D f ≤
      2*h₀*signal k (code k u D x y a) (restrict k f x y a) -
        energy k (code k u D x y a) (restrict k f x y a) := by
  obtain ⟨x,y,a,hxy⟩ := select (2*h₀) (mean k u D f) (square k u D f)
  refine ⟨x,y,a,?_⟩
  unfold four at hxy
  rw [← coefficient,← cost_eq] at hxy
  unfold gain
  linarith only [hxy]

def Varies (r l : ℕ) (u : Ys) (D : Line) (V : Map) (f : Curve) :=
  Cost k V r ∧ (∀ s b X, φ s (V X) = (f s b X:R)) ∧
    (∀ s b X, |(f s b X:ℝ)| ≤ P₀) ∧ P₀^2 ≤ l * gain k z u D f

theorem weak {r l : ℕ} {u : Ys} {D : Line} {V : Map} {f : Curve}
    (h : Varies k z r l u D V f) : LevelGate.Weak k z r l := by
  obtain ⟨x,y,a,ha⟩ := compare k z u D f
  obtain ⟨hv,he,hb,hg⟩ := h
  exact ⟨code k u D x y a,V,restrict k f x y a,linear k u D x y a,hv,
    fun s b X ↦ he s (corners x y a b) X,fun s b X ↦ hb s (corners x y a b) X,
    hg.trans (mul_le_mul_of_nonneg_left ha (by positivity))⟩

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ i in atTop,
    ∃ (A : Type) (_ : Fintype A) (_ : AddCommGroup A), ∃ u D V f,
      Varies (A := A) i (Query.depth c i) (P.eval i) (Q.eval i) u D V f

theorem programs (h : Programs) : LevelGate.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨P,Q,?_⟩
  filter_upwards [hp] with i hi
  obtain ⟨A,hA,gA,u,D,V,f,hv⟩ := hi
  exact weak i _ hv

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelGate.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelSpread
