import FormalProof4FHE.LWE.GSWOneCircularLevelCopiesComparison

/-! # From a polynomial batch of encrypted bits to a single marked row -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelCopies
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
open Recycle (rows)
open IntervalCover (noise)
open FreeSet (aux rounds)
open ActiveSet (Full)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

open OnePairPhase (Cost)

open Recycle (recycle)

open LevelRegression (mse)

/-! ## The price of creating any polynomial number of fresh rows -/

section
variable (k z m : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "n" => Nat.choose (aux k) 2
local notation "D₀" => WideCenter.room k
local notation "λ₀" => WideCenter.radius k
local notation "G" => Recycle.Vec (modulus (FreeSet.index k)) (aux k)

theorem left (hr : 3 ≤ rounds k) :
    Fintype.card G * 2^(2*WideCenter.depth k) ≤ 2^(n-1) := by
  have ht := LevelResample.capacity k hr
  have hw : 0 < w := by unfold width scale; positivity
  have hn : 1 ≤ n := by
    have h : 2^(2*w) ≤ 2^n := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans ht
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
  rw [← pow_succ,Nat.sub_add_cancel hn,mul_assoc,← pow_succ]
  refine le_trans ?_ ht
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold WideCenter.depth; omega))

theorem charge (hr : 3 ≤ rounds k) :
    price k m ≤ (m:ℝ) * (1/2:ℝ)^(WideCenter.depth k) +
      (m:ℝ) * (n:ℝ) * (1/2:ℝ)^(WideCenter.depth k) := by
  apply add_le_add
  · refine RecycleVariance.rate (fun _ : Unit ↦ RecycleVariance.error m) (fun _ ↦ ())
      (fun _ ↦ RecycleVariance.estimate _ _) ?_
    simpa using left k hr
  have hu : (0:ℝ) < (λ₀:ℝ) := by unfold WideCenter.radius; positivity
  have he : (1/2:ℝ)^(WideCenter.depth k) = 1/(λ₀:ℝ) := by
    rw [div_pow,one_pow]
    unfold WideCenter.radius WideCenter.depth
    push_cast
    rfl
  rw [loss,he,Nat.cast_mul,mul_assoc,← mul_div_assoc _ 1 _,mul_one]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hq : (D₀:ℝ) = (λ₀:ℝ)^2 := by
    unfold WideCenter.radius WideCenter.room
    push_cast
    rfl
  rw [hq,div_le_div_iff₀ (by positivity) hu,mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (λ₀:ℝ)]) (Nat.cast_nonneg _)

theorem affordable (P Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ m ≤ P.eval i, 4*((Q.eval i:ℕ):ℝ)*price i m ≤ 1 := by
  let C := 4*Q*(P + P * rowPolynomial)
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 3),
    IntervalDepth.uniform_rate (scaled C WideCenter.decay) 0] with i hr hi
  rw [pow_zero,one_mul] at hi
  intro t ht
  refine le_trans ?_ (((le_max_left _ _).trans hi).trans
    (by rw [div_le_iff₀ (by positivity)]; simp))
  refine le_trans (mul_le_mul_of_nonneg_left (charge i t hr) (by positivity)) ?_
  have hn := IntervalOrdinary.length i
  simp only [C,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,rowPolynomial_eval,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  rw [← add_mul,← mul_assoc]
  gcongr

end

/-! ## Circuit size for an arbitrary output count -/

section
variable (k z m : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "S" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "A₀" => adder (width (FreeSet.index k))
local notation "Coins" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2)
local notation "Flip" => Bits (aux k) → Bool → IntervalTriangle.Table k
local notation "Y" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) m
local notation "Ry" => Fin m → ZMod (modulus (FreeSet.index k))
local notation "C₀" => Recycle.Coins (Nat.choose (aux k) 2 - 1) m
local notation "Sel" => Finset (Fin m)
local notation "Scan" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) m →
  (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))

def CostMany (V : Scan) (u : ℕ) :=
  let S₀ := batch p d m w
  (∀ i : I, Has S₀ w (fun X ↦ (V X).1 i) u) ∧ Has S₀ w (fun X ↦ (V X).2) u

noncomputable def work (L P : Polynomial ℕ) :=
  let size := Tangent.Clique.Direct.Flip.Original.size
  let widthPoly := (Polynomial.X+1)^2
  (size+1)*L*widthPoly*(rowPolynomial*LevelAverage.price + LevelAverage.price) + P

theorem charge_work (L P : Polynomial ℕ) (hm : m ≤ L.eval k) :
    (d+1)*m*w*(n*A₀+A₀) + P.eval k ≤ (work L P).eval k := by
  have he : (work L P).eval k =
      (dimension k+1)*L.eval k*width k*(count k*adder (width k)+adder (width k))+P.eval k := by
    simp only [work,LevelAverage.price,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_ofNat,rowPolynomial_eval,
      Tangent.Clique.Direct.Flip.Original.size_eq]
    rfl
  have hd := IntervalTriangle.room k
  have hn := IntervalOrdinary.length k
  have hw := (IntervalTriangle.widths k).2.2
  rw [he]
  unfold adder
  gcongr

theorem into (c : Col) (U : Sel) (a : C₀ × Ry) :
    Builds S (pull (expand k m c U a.1 a.2) (batch p d m w)) ((d+1)*m*w*(n*A₀+A₀)) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have h : BatchSize S w (fun X ↦ recycle X (matrix c U a.1)) (n*A₀) := by
    simpa only [zero_add] using! recycled hp (input («n» := d) («m» := n)) (matrix c U a.1)
  refine bundle ⟨fun i j ↦ ?_,fun j ↦ ?_⟩
  · simp only [expand,Prod.fst_add,add_zero]
    exact (h.mask i j).budget (Nat.le_add_right _ _)
  simpa only [add_zero] using! plus hp (h.body j) (constant (a.2 j))

theorem circuit (c : Col) (U : Sel) (a : C₀ × Ry) (L P : Polynomial ℕ)
    (hm : m ≤ L.eval k) {V : Scan} (hv : CostMany k m V (P.eval k)) :
    Cost k (simulate k m c U V a) ((work L P).eval k) := by
  have hh (f : Y → R) (hf : Has (batch p d m w) w f (P.eval k)) :
      Has S w (fun X ↦ f (expand k m c U a.1 a.2 X)) ((work L P).eval k) := by
    have ht := (into k m c U a).series (hf.subst (expand k m c U a.1 a.2))
    simpa only [Has,pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
      ← Set.range_comp,Function.comp_def] using! ht.budget (charge_work k m L P hm)
  exact ⟨fun i ↦ hh _ (hv.1 i),hh _ hv.2⟩

end

/-! ## From polynomially many encryptions to a single bit-carrying row -/

section

theorem preserve {p x y c v l : ℝ} (hl : 0 ≤ l) (hp : 4*l*c ≤ 1)
    (hg : p^2 ≤ l*(v-x)) (hy : y ≤ x + 2*p^2*c) : p^2 ≤ (2*l)*(v-y) := by
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg p),hg,mul_le_mul_of_nonneg_left hy hl]

end

section
variable (k z m : ℕ)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "Sel" => Finset (Fin m)
local notation "Scan" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k) m →
  (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))

def Better (r l : ℕ) :=
  ∃ (U : Sel) (V : Scan), CostMany k m V r ∧
    P₀^2 ≤ l*(h₀^2 - risk k z m U V)

theorem single (c : Col) (L P Q : Polynomial ℕ) (hm : m ≤ L.eval k)
    (hp : 4*((Q.eval k:ℕ):ℝ)*price k m ≤ 1) (h : Better k z m (P.eval k) (Q.eval k)) :
    ∃ V : Map, Cost k V ((work L P).eval k) ∧
      P₀^2 ≤ (((2*Q).eval k:ℕ):ℝ)*(h₀^2 - mse k z {c} V) := by
  obtain ⟨U,V,hv,hg⟩ := h
  obtain ⟨a,ha⟩ := fixed k z m c U V
  refine ⟨_,circuit k m c U a L P hm hv,?_⟩
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat]
  exact preserve (Nat.cast_nonneg _) hp hg ha

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ L P Q : Polynomial ℕ, ∀ᶠ i in atTop,
    ∃ m ≤ L.eval i, Better i (Query.depth c i) m (P.eval i) (Q.eval i)

theorem programs (h : Programs) : LevelRegression.Programs := by
  intro c
  obtain ⟨L,P,Q,hp⟩ := h c
  refine ⟨work L P,2*Q,?_⟩
  filter_upwards [hp,affordable L Q,FreeSet.growing.eventually (eventually_ge_atTop 1)]
    with k hk ha hr
  obtain ⟨m,hm,hg⟩ := hk
  let i : Fin (Nat.choose (aux k) 2) := ⟨0,Nat.choose_pos (BinaryGate.many k hr)⟩
  exact ⟨{i},single k _ m i L P Q hm (ha m hm) hg⟩

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelRegression.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelCopies
