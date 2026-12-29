import FormalProof4FHE.LWE.GSWOneCircularRoundOrdinaryError
import FormalProof4FHE.LWE.GSWOneCircularPairGatesCircuit

/-! # Circuit cost and transfer for the rounded observations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundOrdinary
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

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativeBias (uniform_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open RoundTriangle (Report truncate report)
open Sketch (accept)

/-! ## The public conversion uses only truncation wires and ordinary adders -/

section

variable {q p l z y d : ℕ} [NeZero q] [NeZero p] [NeZero l] [NeZero z] [NeZero y]
local notation "Q" => ZMod q
local notation "N" => Nat.choose d 2
local notation "C" => Fin (Nat.choose d 2)
local notation "Tri" => BatchTranscript (ZMod q) d (Nat.choose d 2)

variable {j w t W : ℕ}
local notation "base" => batch q d (Nat.choose d 2) W

omit [NeZero q] [NeZero p] [NeZero l] [NeZero z] [NeZero y] in
theorem gates (hq : q = 2^W) (hl : l = 2^j) (hp : p = 2^w) (hy : y = 2^t)
    (hw : W = j+w) {e : ℕ} (hz : z = 2^e) (he : w = e+t) (E : ℕ) :
    Builds base (pull (adjust l p z y E) (RoundTriangle.wires p y d w t)) (N*t*adder W) := by
  rw [RoundTriangle.wires,pull,Set.image_union,← zero_add (N*t*adder W)]
  apply Builds.parallel
  · rw [← Set.range_comp]
    let H := fun a : Fin d × C × Fin w ↦ fun M : Tri ↦
      (word w ((adjust l p z y E M).1 a.1 a.2.1)).getLsbD a.2.2.val
    have hc (a : Fin d × C × Fin w) : Builds base {H a} 0 := by
      have hx : Has base w (fun M : Tri ↦ truncate l p (M.1 a.1 a.2.1)) 0 :=
        PairGates.top_has hl hp hw (input.mask a.1 a.2.1)
      exact (hx.series (n := 0) (.wires
        (Set.singleton_subset_iff.mpr ⟨a.2.2,rfl⟩))).budget le_rfl
    simpa only [mul_zero] using! bank H hc
  rw [← Set.range_comp]
  have ht : l*z = 2^(j+e) := by rw [hl,hz,pow_add]
  let H := fun a : C × Fin t ↦ fun M : Tri ↦
    (word t ((adjust l p z y E M).2 a.1)).getLsbD a.2.val
  have hc (a : C × Fin t) : Builds base {H a} (adder W) := by
    have hu := plus hq (input (n := d) (m := N) |>.body a.1)
      (constant ((l*(d+E) : ℕ) : Q))
    have hg := PairGates.top_has ht hy (show W = j+e+t by omega) hu
    exact (hg.series (n := 0) (.wires
      (Set.singleton_subset_iff.mpr ⟨a.2,rfl⟩))).budget (by omega)
  simpa only [Fintype.card_prod,Fintype.card_fin] using! bank H hc

end

/-! ## The cost of all boundary crossings is negligible -/

section

open RoundTriangle (maskWidth tail)
variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "q" => modulus (atRoot k)
local notation "p" => 2^(maskWidth k)
local notation "l" => 2^(width (atRoot k) - maskWidth k)
local notation "cap" => widthCost (m.len k) (narrowPrecision (atRoot k))

theorem split (hk : ok) : q = l*p := by
  rw [← pow_add,Nat.sub_add_cancel (RoundTriangle.fits k hk).2.1]
  unfold modulus
  rfl

noncomputable def chargePoly := 2 * (size + (Polynomial.X+1)^4)

theorem room (hk : ok) : cap ≤ chargePoly.eval k := by
  simp only [chargePoly,widthCost,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X,size_eq]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (m.upper k)
    (Nat.pow_le_pow_left (Nat.succ_le_succ hk) _))

theorem large : ∀ᶠ i in atTop,
    widthCost (m.len i) (narrowPrecision (atRoot i)) < 2^(tail i) := by
  have hg : Tendsto tail atTop atTop := by
    rw [tendsto_atTop]
    intro n
    filter_upwards [Mini.Remix.grows.eventually (eventually_ge_atTop (2*n))] with i hi
    rw [RoundTriangle.twice] at hi
    omega
  filter_upwards [hg.eventually (eventually_polynomial_lt (chargePoly.comp (Polynomial.X^2))),
    smaller] with i hi hk
  rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X] at hi
  have hv : i ≤ tail i ^ 2 := by rw [sq]; exact (Nat.lt_succ_sqrt i).le
  exact lt_of_le_of_lt ((room m i hk).trans (Mini.Remix.poly_mono chargePoly hv)) hi

theorem small : negligible (fun i ↦ ENNReal.ofReal
    (fee (m.len i) (narrowPrecision (atRoot i)) (2^(tail i)))) := by
  refine negligible_of_eventuallyLE ?_ (scaled (size^2 * chargePoly) RoundTriangle.tail_small)
  filter_upwards [smaller] with i hi
  apply ENNReal.ofReal_le_ofReal
  rw [fee,Polynomial.eval_mul,Polynomial.eval_pow,size_eq,div_pow,one_pow,mul_one_div,
    ← mul_div_assoc,Nat.cast_pow,Nat.cast_ofNat]
  have hn := (Nat.choose_le_pow (m.len i) 2).trans (Nat.pow_le_pow_left (m.upper i) _)
  have h := room m i hi
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul hn h) (by positivity)

end

/-! ## Comparing conditional acceptance with ordinary binary LWE -/

section

open RoundTriangle (maskWidth tail)
variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "ok" => atRoot k ≤ k
local notation "d" => m.len k
local notation "T" => Nat.choose (m.len k) 2
local notation "W" => width (atRoot k)
local notation "q" => modulus (atRoot k)
local notation "r" => scale k + atRoot k
local notation "w" => maskWidth k
local notation "e" => tail k
local notation "p" => 2^(maskWidth k)
local notation "z" => 2^(tail k)
local notation "y" => 2^(2*(scale k + atRoot k))
local notation "t" => 2*(scale k + atRoot k)
local notation "l" => 2^(width (atRoot k) - maskWidth k)
local notation "E" => narrowPrecision (atRoot k)
local notation "Tr" => NativeTriangle.Table m k
local notation "Obs" => RoundTriangle.Input m k
local notation "Test" => RoundTriangle.Input m k → ProbComp Bool
local notation "Wire" => RoundTriangle.signals m k
local notation "base" => NativeTriangle.signals m k
local notation "Keys" => Bits (m.len k)
local notation "fine" => TableSeed.Masks m k
local notation "coarse" => Recycle.Table (Recycle.Vec (2^(maskWidth k)) (m.len k)) (Nat.choose (m.len k) 2)
local notation "tape" => Fin (Nat.choose (m.len k) 2) → Associated.Tape (atRoot k)
local notation "cap" => widthCost (m.len k) (narrowPrecision (atRoot k))
local notation "error" => fee (m.len k) (narrowPrecision (atRoot k)) (2^(tail k))

def compile (F : Test) : Tr → ProbComp Bool := F ∘ adjust l p z y E

noncomputable def budget (P : Polynomial ℕ) :=
  let w₀ := (Polynomial.X+1)^2
  size^2*w₀*(w₀*(4*w₀+2)) + P

theorem efficient (hk : ok) (P : Polynomial ℕ) (F : Test)
    (hf : Mixture Wire F (P.eval k)) :
    Mixture base (compile m k F) ((budget P).eval k) := by
  have hw := (RoundTriangle.fits k hk).2.1
  have hh := (RoundTriangle.fits k hk).2.2
  have he : w = e+t := by unfold maskWidth; omega
  have hc := gates («d» := d) (show q = 2^W by unfold modulus; rfl)
    (show l = 2^(W-w) from rfl) (show p = 2^w from rfl) (show y = 2^t from rfl)
    (Nat.sub_add_cancel hw).symm (show z = 2^e from rfl) he E
  obtain ⟨I,hI,v,f,hv,ht,hf',ha⟩ := NativeCoupled.compose _ hc hf
  refine ⟨I,hI,v,f,hv,ht,fun i ↦ (hf' i).budget ?_,ha⟩
  have hn := (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left (m.upper k) _)
  have h₀ : t ≤ (k+1)^2 := (by omega : t ≤ w).trans (hw.trans hh)
  have h₁ : W ≤ (k+1)^2 := hh
  simp only [budget,adder,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_pow,size_eq]
  gcongr

noncomputable def conditional (s : Keys) (F : Test) :=
  |(𝔼 A : coarse, accept (F (report z y r s A false))) - score ($ᵗ Obs) F|

theorem finite (hk : ok) (hd : cap < z) (s : Keys) (F : Test) :
    conditional m k s F ≤ error + VectorOnly.deviation k s 0 (compile m k F) := by
  let G := compile m k F
  let outcome := fun f : tape ↦ 𝔼 X : fine,
    accept (G (encode (binaryEmbed s) X (Associated.fill idx T f)))
  have h : |(𝔼 A : coarse, accept (F (report z y r s A false))) -
      (𝔼 f, outcome f)| ≤ error := by
    rw [← Finset.expect_const (ι := tape) Finset.univ_nonempty
      (𝔼 A : coarse, accept (F (report z y r s A false)))]
    exact uniform_average _ _ fun f ↦ at_key (split k hk) (RoundTriangle.output_bits k)
      E r hd s (Associated.fill idx T f) (fun _ ↦ Associated.bounded _ _) F
  have hf : score ($ᵗ Tr) G = score ($ᵗ Obs) F :=
    fair (split k hk) (RoundTriangle.output_bits k) E F
  unfold conditional
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  rw [← hf]
  simp only [VectorOnly.deviation,VectorOnly.assemble,VectorOnly.increment,
    Bool.false_eq_true,ite_false,add_zero,outcome,G,Sketch.accept,encode,Recycle.batch]
  exact le_rfl

theorem aggregate (F : Test) :
    RoundTriangle.bias m k false F ≤ 𝔼 s, conditional m k s F := by
  have h := Finset.abs_expect_le Finset.univ fun s : Keys ↦
    (𝔼 A : coarse, accept (F (report z y r s A false))) - score ($ᵗ Obs) F
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at h
  simp only [RoundTriangle.bias,RoundTriangle.draw,RoundTriangle.source,score,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  simpa only [score,conditional,Sketch.accept,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] using h

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundOrdinary
