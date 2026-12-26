import FormalProof4FHE.LWE.GSWOneCircularNativeParityFamily
import FormalProof4FHE.LWE.GSWOneCircularNativeCubeSecurity

/-! # A fresh response under polynomial tests of selected mask words -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeWord
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## Testing one response against random choices of mask words -/

section

variable {n m u q r b k w : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
local notation "Rows" => Fin u → ZMod q
local notation "Tickets" => Bits u
local notation "Fee" => (1/2:ℝ)^k
local notation "RoomFor" => NativeCube.Room u (r+1) w b k
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeBias (correlated independentMean)
open NativePublic (run bump front)
open NativeParity (Slice accept offset sum_body shift_diff offset_run)
open NativeHalf (after)

/-- All responses and the other mask words can be fixed arbitrarily.
The bound concerns the acceptance probability on the resulting slice. -/
def Local (r b : ℕ) (j : Pos) (e : Sel) (F : Test) :=
  ∀ X, Slice j e X → Dual r (2^b) (fun x ↦ accept F (X x))

theorem Local.shift {j : Fin m} {e : Fin u ↪ Fin n} {F : BatchTranscript (ZMod q) n m → ProbComp Bool}
    (h : Local r b j e F) (Z : Raw) : Local r b j e (NativePublic.shift Z F) :=
  fun _ hx ↦ h _ (hx.translate Z)

def vector (e : Sel) (T : Rows) (x : Tickets) : Fin n → Q :=
  ∑ i, Pi.single (e i) (if x i then T i else 0)

def column (e : Sel) (j : Pos) (T : Rows) (x : Tickets) : Mask :=
  fun a c ↦ if j = c then vector e T x a else 0

theorem column_slice (j : Pos) (e : Sel) (A : Mask) (v : Body) (T : Rows) :
    Slice j e (fun x ↦ (A + column e j T x,v)) := by
  refine ⟨fun _ _ ↦ rfl,?_⟩
  intro a c x y h
  simp only [Matrix.add_apply,column]
  split
  next hc =>
    rw [vector,vector,Finset.sum_apply,Finset.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : e i = a
    · rw [h i he hc]
    simp [Pi.single_eq_of_ne (Ne.symm he)]
  rfl

theorem effect (s : K) (e : Sel) (hs : ∀ i, s (e i) = true) (T : Rows) (x : Tickets) :
    binaryEmbed s ⬝ᵥ vector e T x = binarySubsetSum T x := by
  simp [vector,binarySubsetSum,dotProduct_sum,dotProduct_single,binaryEmbed,hs]

theorem image (s : K) (e : Sel) (hs : ∀ i, s (e i) = true) (j : Pos)
    (T : Rows) (x : Tickets) :
    binaryEmbed s ᵥ* column e j T x = Pi.single j (binarySubsetSum T x) := by
  funext c
  by_cases h : c = j
  · subst c
    simpa [vecMul,column] using effect s e hs T x
  simp [vecMul,column,Ne.symm h]

noncomputable def table (s : K) (e : Sel) (j : Pos) (F : Test)
    (A : Mask) (v : Body) (T : Rows) (z : Q) (x : Tickets) :=
  accept F ((A + column e j T x,binaryEmbed s ᵥ* A + v) + bump j z)

theorem table_dual (s : K) (e : Sel) (j : Pos) (F : Test) (hf : Local r b j e F)
    (A : Mask) (v : Body) (T : Rows) (z : Q) :
    Dual r (2^b) (table s e j F A v T z) :=
  hf _ ((column_slice j e A (binaryEmbed s ᵥ* A + v) T).translate (bump j z))

theorem table_eq (s : K) (e : Sel) (hs : ∀ i, s (e i) = true) (j : Pos) (F : Test)
    (A : Mask) (v : Body) (T : Rows) (z : Q) (x : Tickets) :
    table s e j F A v T (binarySubsetSum T x + z) x =
      accept F ((A + column e j T x,binaryEmbed s ᵥ* (A + column e j T x) + v) + bump j z) := by
  simp only [table,bump,Prod.mk_add_mk,add_zero,vecMul_add,image s e hs,Pi.single_add]
  rw [add_right_comm _ _ v]
  simp only [add_assoc]

variable [NeZero q]

def bottom (h : ℕ) (z : Q) : Q := ((z.val % 2^h : ℕ) : Q)

theorem bottom_rep (h : ℕ) : Representative h (bottom h : Q → Q) := by
  intro z
  refine ⟨(↑(z.val / 2^h) : Q),?_⟩
  rw [bottom,nsmul_eq_mul,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

theorem at_column (hq : q = 2^w) (h : RoomFor) (s : K) (e : Sel) (j : Pos)
    (F : Test) (hf : Local r b j e F) (A : Mask) (v : Body) :
    (𝔼 x, |correlated (bottom (r+1)) (table s e j F A v) x -
      independentMean (table s e j F A v) x|) ≤ Fee := by
  apply le_of_pow_le_pow_left₀ (show (2:ℕ)^(r+1) ≠ 0 by positivity) (by positivity)
  have hm := NativeCube.absolute_comparison (NativeCube.pullsBack_id Q u) _
    (bottom_rep (r+1)) (table s e j F A v) (table_dual s e j F hf A v)
  rw [show Fintype.card Q = 2^w from (ZMod.card q).trans hq,Nat.cast_pow,Nat.cast_ofNat] at hm
  exact hm.trans (NativeCube.rate h)

end

/-! ## Smoothing the extra low bits in the response -/

section

variable {n m u q r b k w : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
local notation "IID" => ProbComp.sampleIID m
local notation "Tickets" => Bits u
local notation "Fee" => (1/2:ℝ)^k
local notation "RoomFor" => NativeCube.Room u (r+1) w b k
open NativeCube (Dual Room Representative Tree tree_dual)
open NativeBias (correlated independentMean)
open NativePublic (run bump front)
open NativeParity (Slice accept offset sum_body shift_diff offset_run)
open NativeHalf (after)

variable [NeZero q]
open HelperEntropy (exchange)

noncomputable def perturbed (χ : ProbComp Q) (h : ℕ) (s : K) (j : Pos) (e : Sel) (F : Test) :=
  𝔼 A : Mask, expectation (IID χ) fun v ↦
    𝔼 x, correlated (bottom h) (table s e j F A v) x

noncomputable def base (χ : ProbComp Q) (s : K) (j : Pos) (e : Sel) (F : Test) :=
  𝔼 A : Mask, expectation (IID χ) fun v ↦
    𝔼 x, independentMean (table s e j F A v) x

theorem gap (hq : q = 2^w) (h : RoomFor) (χ : ProbComp Q)
    (s : K) (j : Pos) (e : Sel) (F : Test) (hf : Local r b j e F) :
    |perturbed χ (r+1) s j e F - base χ s j e F| ≤ Fee := by
  refine uniform_average _ _ fun A ↦ iid_average _ _ _ fun v _ ↦ ?_
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (at_column hq h s e j F hf A v)

theorem base_shift (χ : ProbComp Q) (s : K) (j : Pos) (e : Sel) (F : Test) (z : Q) :
    base χ s j e (after F j z) = base χ s j e F := by
  have hi (A : Mask) (v : Body) (x : Tickets) :
      independentMean (table s e j (after F j z) A v) x =
        independentMean (table s e j F A v) x := by
    apply Finset.expect_congr rfl
    intro T _
    apply Fintype.expect_equiv (Equiv.addRight z)
    intro a
    have ha : (bump j a + bump j z : Raw) = bump j (a+z) := by simp [bump,Pi.single_add]
    simp only [table,NativeParity.accept,after,Equiv.coe_addRight,add_assoc,ha]
  simp only [base,hi]

theorem same_mean {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    {c : ℝ} (h : ∀ x, f x = c) : (𝔼 x, f x) = c := by
  rw [show f = fun _ ↦ c from funext h,Finset.expect_const Finset.univ_nonempty]

theorem perturbed_eq (χ : ProbComp Q) (h : ℕ) (s : K) (j : Pos) (e : Sel)
    (hs : ∀ i, s (e i) = true) (F : Test) :
    perturbed χ h s j e F = 𝔼 z : Q, run χ s (bump j (bottom h z)) F := by
  simp only [perturbed,correlated,exchange,table_eq s e hs]
  rw [Finset.expect_comm]
  refine same_mean fun x ↦ ?_
  rw [Finset.expect_comm]
  refine same_mean fun T ↦ ?_
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro z _
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight (column e j T x)) _ _ fun _ ↦ rfl

variable (R t : ℕ) {B : ℕ}
local notation "µ" => UniformInterval.sample q R t
local notation "cost" => Reduction.loss m R t B
local notation "mag" => LatticeCrypto.centeredRepr

theorem flood (h : ℕ) (hb : 2^h ≤ B) (s : K) (j : Pos) (F : Test) (z : Q) :
    |run µ s (bump j (bottom h z)) F - run µ s 0 F| ≤ cost := by
  have hv (a : Pos) : (mag ((Pi.single j (bottom h z) : Body) a)).natAbs ≤ B := by
    by_cases ha : a = j
    · subst a
      rw [Pi.single_eq_same,bottom]
      exact (centeredRepr_natCast_natAbs_le _).trans ((Nat.mod_lt _ (by positivity)).le.trans hb)
    simpa [ha] using (centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le B)
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,add_zero]
  refine uniform_average _ _ fun A ↦ ?_
  have hu := Affine.Lossy.flood R t B (binaryEmbed s ᵥ* A) _ hv (fun y ↦ F (A,y))
  have he := (abs_probOutput_toReal_sub_le_tvDist _ _).trans hu
  simp only [PartialSearch.event] at he
  simp only [bump,Prod.mk_add_mk,add_zero,add_right_comm (binaryEmbed s ᵥ* A) _
    (Pi.single j (bottom h z))]
  exact he

/-- A uniform estimate over translations, so the response hybrid
can start from any previously shifted columns. -/
def Accurate (χ : ProbComp Q) (r : ℕ) (δ : ℝ) (s : K) (j : Pos) (e : Sel) (F : Test) :=
  ∀ Z : Raw, |perturbed χ (r+1) s j e (NativePublic.shift Z F) -
    base χ s j e (NativePublic.shift Z F)| ≤ δ

theorem Accurate.shift {χ : ProbComp (ZMod q)} {δ : ℝ} {s : Bits n} {j : Fin m}
    {e : Fin u ↪ Fin n} {F : BatchTranscript (ZMod q) n m → ProbComp Bool}
    (h : Accurate χ r δ s j e F) (Z : Raw) : Accurate χ r δ s j e (NativePublic.shift Z F) := by
  intro W
  have ht : NativePublic.shift W (NativePublic.shift Z F) = NativePublic.shift (W+Z) F := by
    funext X
    simp only [NativePublic.shift,add_assoc]
  rw [ht]
  exact h _

theorem Local.accurate {j : Fin m} {e : Fin u ↪ Fin n}
    {F : BatchTranscript (ZMod q) n m → ProbComp Bool}
    (h : Local r b j e F) (hq : q = 2^w) (hr : RoomFor) (χ : ProbComp Q) (s : K) :
    Accurate χ r Fee s j e F :=
  fun Z ↦ gap hq hr χ s j e _ (h.shift Z)

theorem to_base {δ : ℝ} (hb : 2^(r+1) ≤ B)
    (s : K) (j : Pos) (e : Sel) (hs : ∀ i, s (e i) = true)
    (F : Test) (hf : Accurate µ r δ s j e F) :
    |run µ s 0 F - base µ s j e F| ≤ cost + δ := by
  have hh := hf 0
  rw [show NativePublic.shift 0 F = F by funext X; simp [NativePublic.shift]] at hh
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hh)
  rw [abs_sub_comm,perturbed_eq µ _ s j e hs]
  conv_lhs =>
    arg 1
    rhs
    rw [← Finset.expect_const (ι := Q) Finset.univ_nonempty (run µ s 0 F)]
  exact uniform_average _ _ (flood R t (r+1) hb s j F)

theorem one {δ : ℝ} (hb : 2^(r+1) ≤ B)
    (s : K) (j : Pos) (e : Sel) (hs : ∀ i, s (e i) = true)
    (F : Test) (hf : Accurate µ r δ s j e F) (z : Q) :
    |run µ s 0 F - run µ s 0 (after F j z)| ≤ 2 * (cost + δ) := by
  have ha := to_base R t hb s j e hs _ (hf.shift (bump j z))
  change |run µ s 0 (after F j z) - base µ s j e (after F j z)| ≤ _ at ha
  rw [base_shift,abs_sub_comm] at ha
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (to_base R t hb s j e hs F hf) ha)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeWord
