import FormalProof4FHE.LWE.GSWOneCircularLevelSpreadSecurity

/-! # Taking phase differences with one response changed -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelUniform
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
open FreeSet (aux)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

open OnePairPhase (Cost)

open BinaryGate (shift)

open LevelSpread (spread)

/-! ## Testing a mean with a bounded centered weight -/

section
variable {A : Type} [Fintype A] [AddCommGroup A]

structure Centered (u : A → ℝ) : Prop where
  zero : (𝔼 x, u x) = 0
  bounded : ∀ x, |u x| ≤ 1

theorem weighted {u : A → ℝ} (hu : Centered u) (f : A → ℝ) :
    (𝔼 x, u x * f x) ≤ spread f := by
  have he (x : A) : (𝔼 y, u x * (f x - f y)) = u x * f x - u x * (𝔼 y, f y) := by
    rw [← Finset.mul_expect,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
      mul_sub]
  have h : (𝔼 x, 𝔼 y, u x * (f x - f y)) = 𝔼 x, u x * f x := by
    simp only [he,Finset.expect_sub_distrib,← Finset.expect_mul,hu.zero,zero_mul,sub_zero]
  rw [← h]
  refine Finset.expect_le_expect fun x _ ↦ Finset.expect_le_expect fun y _ ↦ ?_
  apply (le_abs_self _).trans
  rw [abs_mul,abs_sub_comm]
  exact (mul_le_mul_of_nonneg_right (hu.bounded x) (abs_nonneg _)).trans_eq (one_mul _)

theorem twice (F : A → A → ℝ) :
    (𝔼 a, 𝔼 t, F a (a+t)) = 𝔼 a, 𝔼 b, F a b := by
  exact Finset.expect_congr rfl fun x _ ↦ Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl

theorem choose_shift {u : A → ℝ} (hu : Centered u) (F G : A → A → ℝ)
    {h : ℝ} (hh : 0 ≤ h) :
    ∃ t, (𝔼 a, 𝔼 b, (h * (u a * F a b) - G a b)) ≤
      h * spread (fun a ↦ F a (a+t)) - 𝔼 a, G a (a+t) := by
  let J := fun a b ↦ h * (u a * F a b) - G a b
  obtain ⟨t,ht⟩ := LevelSpread.best fun t ↦ 𝔼 a, J a (a+t)
  rw [Finset.expect_comm, twice J] at ht
  refine ⟨t,ht.trans ?_⟩
  unfold J
  rw [Finset.expect_sub_distrib,← Finset.mul_expect]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (weighted hu _) hh) le_rfl

end

/-! ## Changing a single response before the public row computation -/

section
variable (k z m : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "S" => IntervalTriangle.signals k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "φ" => BinaryGate.phase k
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)

def line (c : Col) : R →+ Ys where
  toFun a := Pi.single c a
  map_zero' := by simp
  map_add' x y := by ext; simp [Pi.single_apply]; split <;> simp

def translate (c : Col) (a : R) (X : Tr) := LevelSpread.add k (line k c a) X

theorem twice_translate (c : Col) (a b : R) (X : Tr) :
    translate k c b (translate k c a X) = translate k c (a+b) X := by
  simp [translate,LevelSpread.add,add_assoc]

def response (c : Col) (b : R) (X : Tr) : Tr := (X.1,Function.update X.2 c b)

theorem translate_eq (c : Col) (a : R) (X : Tr) :
    translate k c a X = response k c (X.2 c + a) X := by
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j = c
  · subst j
    simp [translate,LevelSpread.add,line,response]
  simp [translate,LevelSpread.add,line,response,h]

def change (V : Map) (c : Col) (t : R) (X : Tr) : Row := V X - V (translate k c t X)

def value (V : Map) (s : Ks) (X Y : Tr) :=
  mag (φ s (V X) - φ s (V Y))

def output (V : Map) (c : Col) (t : R) (s : Ks) (_ : R) (X : Tr) :=
  value k V s X (translate k c t X)

theorem phase_value (V : Map) (s : Ks) (X Y : Tr) :
    φ s (V X - V Y) = (value k V s X Y : R) := by
  rw [value,LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs]
  simp only [BinaryGate.phase,Prod.fst_sub,Prod.snd_sub,dotProduct_sub]
  abel

theorem bounded (V : Map) (s : Ks) (X Y : Tr) : |(value k V s X Y : ℝ)| ≤ P₀ := by
  have hb : (value k V s X Y).natAbs ≤ p := by
    rw [value,LatticeCrypto.centeredRepr_eq_valMinAbs]
    exact (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)
  have he : |value k V s X Y| ≤ (p:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hb
  exact_mod_cast he

noncomputable def work (P : Polynomial ℕ) := P + BinaryGate.work P

theorem circuit (V : Map) (c : Col) (t : R) (P : Polynomial ℕ)
    (hv : Cost k V (P.eval k)) : Cost k (change k V c t) ((work P).eval k) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have hr {f : Tr → R} (h : Has S w f (P.eval k)) :
      Has S w (fun X ↦ f X - f (translate k c t X)) ((work P).eval k) := by
    have ht := BinaryGate.translated hp ((0,line k c t) : Tr) h
    simp only [Prod.add_def,add_zero] at ht
    simp only [translate,LevelSpread.add,sub_eq_add_neg]
    refine (plus hp h (negate hp ht)).budget ?_
    rw [work,Polynomial.eval_add]
    have := BinaryGate.budget k P
    omega
  exact ⟨fun i ↦ hr (hv.1 i),hr hv.2⟩

end

/-! ## A constant response shift suffices for the gain experiment -/

section
variable (k z m : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "Wave" => ZMod (modulus (FreeSet.index k)) → ℝ

noncomputable def changeVal (V : Map) (c : Col) (s : Ks) (X : Tr) (a b : R) :=
  (value k V s (translate k c a X) (translate k c b X) : ℝ)

noncomputable def first (V : Map) (c : Col) (a b : R) :=
  𝔼 s : Ks, expectation (fresh s) fun X ↦ changeVal k V c s X a b

noncomputable def second (V : Map) (c : Col) (a b : R) :=
  𝔼 s : Ks, expectation (fresh s) fun X ↦ (changeVal k V c s X a b)^2

noncomputable def contrast (V : Map) (c : Col) (u : Wave) :=
  𝔼 a, 𝔼 b, (h₀/2 * (u a * first k V c a b) - second k V c a b)

theorem first_eq (V : Map) (c : Col) (t : R) :
    (fun a ↦ first k V c a (a+t)) =
      LevelSpread.mean k 0 (line k c) (output k V c t) := by
  funext a
  simp only [first,changeVal,LevelSpread.mean,zero_add,output]
  change _ = 𝔼 s : Ks, expectation (fresh s) fun X ↦
    (value k V s (translate k c a X) (translate k c t (translate k c a X)):ℝ)
  simp only [twice_translate]

theorem second_eq (V : Map) (c : Col) (t a : R) :
    second k V c a (a+t) =
      LevelSpread.square k 0 (line k c) (output k V c t) a := by
  simp only [second,changeVal,LevelSpread.square,zero_add,output]
  change _ = 𝔼 s : Ks, expectation (fresh s) fun X ↦
    (value k V s (translate k c a X) (translate k c t (translate k c a X)):ℝ)^2
  simp only [twice_translate]

theorem enough (V : Map) (c : Col) (u : Wave) (hu : Centered u) (P : Polynomial ℕ)
    (hv : Cost k V (P.eval k)) {l : ℕ} (hc : P₀^2 ≤ l*contrast k z V c u) :
    LevelGate.Weak k z ((work P).eval k) l := by
  obtain ⟨t,ht⟩ := choose_shift hu (first k V c) (second k V c) (show 0 ≤ h₀/2 by positivity)
  simp only [first_eq,second_eq] at ht
  refine LevelSpread.weak k z (V := change k V c t) (D := line k c) (u := 0)
    (f := output k V c t) ⟨circuit k V c t P hv,fun s _ X ↦ ?_,fun s _ X ↦ ?_,
    hc.trans (mul_le_mul_of_nonneg_left ht (by positivity))⟩
  · exact phase_value k V s X (translate k c t X)
  exact bounded k V s X (translate k c t X)

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelUniform
