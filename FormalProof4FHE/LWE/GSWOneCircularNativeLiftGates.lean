import FormalProof4FHE.LWE.GSWOneCircularNativeLiftStable

/-! # The small binary LWE tests with gate bounds -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLift
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open Amplify (swapE pure_flag)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## Circuits for the two smaller LWE comparisons -/

section

variable {q u n d m v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "U" => ZMod u
local notation "AUX" => Fin d → ZMod v
local notation "Body" => Fin m → ZMod v
local notation "Err" => Fin n → Fin m → ZMod v
local notation "Seed" => Fin d → Bits n
local notation "Coins" => Fin n → Bits d × (Fin m → ZMod v) × (Fin m → ZMod v)
local notation "Samples" => BatchTranscript (ZMod v) d m
local notation "Choice" => Option (Bits n)
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Mid" => BatchTranscript (ZMod v) n m
local notation "Read" => BatchTranscript (ZMod q) n m → Bool
local notation "BigBody" => Fin m → ZMod q

open Affine.Lossy.Gates (dotCost)
local notation "rowGates" => Affine.Lossy.Gates.rowCost
variable {l w a : ℕ}
local notation "Source" => batch v d m w
local notation "Target" => batch q n m (l+w)

def work (n d m w t a : ℕ) :=
  (n+1)*m*t*(rowGates d w + dotCost n w (rowGates d w) + adder t) + a

omit [NeZero q] [NeZero v] in
theorem lift_gates (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    {F : Read} (hf : Builds Target {F} a) (L : Low) (e : BigBody)
    (X : Samples → Mid)
    (hx : BatchSize Source w X (rowGates d w + dotCost n w (rowGates d w))) :
    Builds Source {(fun Y ↦ inspect F L e (X Y).1 (X Y).2)} (work n d m w (l+w) a) := by
  let U' := fun Y ↦ NativeResize.widen q L (X Y) e
  have hp : q = 2^(l+w) := by rw [pow_add,← hu,← hv,hq]
  have hs : BatchSize Source (l+w) U'
      (rowGates d w + dotCost n w (rowGates d w) + adder (l+w)) := by
    constructor
    · intro i j
      exact (HelperEntropy.join_has hu hv hq (L.1 i j) (hx.mask i j)).budget
        (Nat.le_add_right _ _)
    intro j
    exact (plus hp (HelperEntropy.join_has hu hv hq (L.2 j) (hx.body j))
      (constant (e j))).budget (by omega)
  simpa only [pull,Set.image_singleton] using! (bundle hs).series (hf.subst U')

omit [NeZero q] in
theorem simulate_gates (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    {F : Read} (hf : Builds Target {F} a) (L : Low) (e : BigBody)
    (s : Choice) (z : Body) (j : Fin n) (x : Coins) :
    Builds Source {simulate (inspect F L e) s z j x} (work n d m w (l+w) a) := by
  let A (Y : Samples) := Matrix.of (NativeBias.replace j x Y)
  have hm (i : Fin n) (b : Fin m) : Has Source w (fun Y ↦ A Y i b) (rowGates d w) :=
    NativeBias.substitute_has (Function.Embedding.refl _) hv j x b i
  refine lift_gates hu hv hq hf L e (fun Y ↦ (A Y,output s (A Y) z)) ?_
  constructor
  · exact fun i b ↦ (hm i b).budget (Nat.le_add_right _ _)
  intro b
  cases s with
  | none => exact (constant (z b)).budget (Nat.zero_le _)
  | some s =>
    exact (Affine.Lossy.Gates.linear hv A hm (binaryEmbed s) b).budget (Nat.le_add_left _ _)

omit [NeZero q] in
theorem response_gates (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    {F : Read} (hf : Builds Target {F} a) (L : Low) (e : BigBody)
    (E : Err) (C : Seed) (z : AUX) :
    Builds Source {shifted (embed (inspect F L e) E C) z} (work n d m w (l+w) a) := by
  let X := fun Y : Samples ↦ (NativeSpread.matrix C E Y.1,z ᵥ* Y.1 + Y.2)
  refine lift_gates hu hv hq hf L e X ?_
  constructor
  · intro i j
    exact (Affine.Lossy.Gates.shifted hv (fun b ↦ mat C i b) (fun _ ↦ E i)
      (fun _ ↦ constant _) j).budget (Nat.le_add_right _ _)
  intro j
  exact (Affine.Lossy.Gates.shifted hv z Prod.snd (fun b ↦ input.body b) j).budget
    (Nat.le_add_right _ _)

end

/-! ## An explicit reduction for tests of fresh batches -/

section

variable {q u n d m v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "V" => ZMod v
local notation "words" => Bits n
local notation "noise" f:arg => ProbComp.sampleIID m f
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Read" => BatchTranscript (ZMod q) n m → Bool
local notation "mag" => LatticeCrypto.centeredRepr
local notation "W" t:arg l:arg => UniformInterval.sample q t l
local notation "Loss" t:arg l:arg a:arg => Reduction.loss m t l a

theorem low_bound (hq : q = u*v) (F : Read) (s : words) (t l : ℕ) :
    NativeSpread.cost (W t l) F (binaryEmbed s) ≤
      Loss t l (u+n*u) + 𝔼 L : Low, risk (noise (W t l)) (v := v) (inspect F L) s := by
  unfold NativeSpread.cost
  refine (abs_sub_le _ (𝔼 L : Low, atLow v F L (W t l) (some s)) _).trans ?_
  rw [abs_sub_comm (NativeSpread.fixed _ _ _)]
  apply add_le_add (real_low hq F s t l)
  rw [← fair_low hq F (W t l),← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem finite {I : Type} [Fintype I] [Nonempty I] (X : I → Bits n)
    {w l a : ℕ} (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v) {F : Read}
    (hf : Builds (batch q n m (l+w)) {F} a) (d t r B : ℕ)
    (η : ProbComp V) (hη : ∀ x ∈ support η, (mag x).natAbs ≤ B)
    {δ : ℝ} (he : 0 ≤ δ) (hd : SmallCost v d m w (work n d m w (l+w) a) η δ) :
    (𝔼 i, NativeSpread.cost (W t r) F (binaryEmbed (X i))) ≤
      Loss t r (u+n*u) + (2 * n * δ + Loss t r (u * (B+n*B)) + NativeSpread.charge X d δ) := by
  refine (Finset.expect_le_expect fun i _ ↦ low_bound hq F (X i) t r).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,Finset.expect_comm]
  apply add_le_add le_rfl
  apply Finset.expect_le Finset.univ_nonempty
  intro L _
  exact NativeSpread.comparison _ (inspect F L) X d η he (stability hq F L d t r B η hη)
    (fun e s z j x ↦ hd _ (simulate_gates hu hv hq hf L e s z j x))
    (fun e E C z ↦ hd _ (response_gates hu hv hq hf L e E C z))

end

/-! ## The native assumption pays for every compiled test -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "J" => atRoot k
local notation "D" => dimension (atRoot k)
local notation "R" => count (atRoot k)
local notation "W" => width k
local notation "w" => width (atRoot k)
local notation "ok" => atRoot k ≤ k

theorem work_le (P : Polynomial ℕ) (hk : ok) :
    work N D M w W (P.eval k) ≤ ((HelperEntropy.work P).comp (Polynomial.X^2)).eval J := by
  have hw : w ≤ W := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have hp : 0 < R := Fin.pos (publicColumn (native J) (n := D) (NativePublic.first J))
  have hr : Affine.Lossy.Gates.rowCost D w ≤ (R+R) * (Affine.Lossy.Gates.rowCost D w + adder w) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  refine le_trans ?_ (HelperEntropy.work_bound k P hk)
  dsimp only [work,HelperEntropy.totalCost,Affine.Lossy.Gates.dotCost]
  have ha : adder w ≤ adder W := by unfold adder; gcongr
  gcongr

theorem length_le (k : ℕ) : count k ≤ (rowPolynomial.comp (Polynomial.X^2)).eval (atRoot k) := by
  rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
  exact (rowPolynomial_eval k).symm.le.trans
    (poly_mono rowPolynomial (by have := square_bound k; omega))

theorem work_mono {d : ℕ} (hd : d ≤ D) (a : ℕ) :
    work N d M w W a ≤ work N D M w W a := by
  unfold work Affine.Lossy.Gates.rowCost Affine.Lossy.Gates.dotCost
  gcongr

theorem binary_cost (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) ∧ negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, SmallCost (modulus (atRoot i)) (dims (atRoot i)) (count i)
        (width (atRoot i))
        (work (dimension i) (dims (atRoot i)) (count i) (width (atRoot i))
          (width i) (P.eval i)) (medium (atRoot i)) (δ i) := by
  obtain ⟨δ,hδ,h⟩ := NativeExtend.secure_at dims hd hl (rowPolynomial.comp (Polynomial.X^2))
    ((HelperEntropy.work P).comp (Polynomial.X^2))
  refine ⟨fun i ↦ max (δ (atRoot i)) 0,fun _ ↦ le_max_right _ _,?_,?_⟩
  · refine negligible_of_le ?_ (index_negligible hδ)
    intro i
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_le le_rfl bot_le
  filter_upwards [smaller] with i hi
  intro F hf
  have hh := h _ _ (length_le i) (fun x ↦ pure (F x)) (by
    refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ F,fun _ ↦ zero_le_one,by simp,
      fun _ ↦ hf.budget ((work_mono i (hd _) _).trans (work_le i P hi)),fun _ ↦ ?_⟩
    simp)
  simp only [NativeSpread.cost_binary]
  exact hh.trans (le_max_left _ _)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLift
