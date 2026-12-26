import FormalProof4FHE.LWE.GSWOneCircularNativeResizeLift

/-! # The lifted secret distribution and its Boolean circuit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeResize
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

/-! ## Acceptance under each fixed hidden secret -/

section

variable {q u v n m r : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Q" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "C" => Recycle.Coins r m
local notation "rows" => Recycle.rows
local notation "Vec" => Recycle.Vec v n
local notation "SmallMask" => Recycle.Table (Recycle.Vec v n) r
local notation "SmallBody" => Fin r → ZMod v
local notation "LargeMask" => Recycle.Table (Recycle.Vec v n) m
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "W" => UniformInterval.sample q

open Recycle (mix recycle)
open HelperEntropy (uniform body_join)

def original (χ : ProbComp Q) (F : Reader) (s : Bits n) (M : Mask) : ProbComp Bool := do
  let e ← ProbComp.sampleIID m χ
  F (M,binaryEmbed s ᵥ* M + e)

def ready (u : ℕ) [NeZero u] (χ : ProbComp Q) (F : Reader) (s : Bits n)
    (Y : LargeMask) : ProbComp Bool := do
  let L ← $ᵗ BatchTranscript (ZMod u) n m
  original χ F s (HelperEntropy.join q L.1 (rows Y))

theorem lifted_mask (hq : q = u*v) (χ : ProbComp Q) (F : Reader) (s : Bits n) :
    (𝔼 Y : LargeMask, Pr[= true | ready u χ F s Y].toReal) =
      score (Tangent.Twin.fixed χ m s) F := by
  have ht : score (Tangent.Twin.fixed χ m s) F =
      𝔼 M, Pr[= true | original χ F s M].toReal := by
    simp only [score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,original,
      PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [ht,HelperEntropy.uniform hq]
  simp only [ready,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]
  rw [NativePad.avg_prod (X := Matrix (Fin n) (Fin m) U)]
  simp only [Finset.expect_const Finset.univ_nonempty]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  exact Fintype.expect_equiv rows _ _ fun _ ↦ rfl

theorem compare_at (hq : q = u*v) (R t : ℕ) (F : Reader) (s : Bits n) (A : SmallMask)
    (f : SmallBody) (B : ℕ) (hf : ∀ j, (mag (f j)).natAbs ≤ B) (c : C) :
    |Pr[= true | loadBatch u (W R t) F (recycle (Recycle.encode (binaryEmbed s) A f) c)].toReal -
      Pr[= true | ready u (W R t) F s (mix A c)].toReal| ≤
        Reduction.loss m R t (movement n r u B) := by
  rw [Recycle.encode_mix]
  simp only [loadBatch,ready,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun L ↦ ?_
  let A' := HelperEntropy.join q L.1 (rows (mix A c))
  have hh := Affine.Lossy.flood R t (movement n r u B) (binaryEmbed s ᵥ* A')
    (discrepancy hq s L (mix f c)) (move_le hq s L f B hf c) (fun y ↦ F (A',y))
  simp only [original,widen,phase hq]
  simpa only [PartialSearch.event,A'] using (abs_probOutput_toReal_sub_le_tvDist _ _).trans hh

theorem estimate (hq : q = u*v) (R t : ℕ) (F : Reader) (s : Bits n)
    (f : SmallBody) (B : ℕ) (hf : ∀ j, (mag (f j)).natAbs ≤ B) :
    |(𝔼 A : SmallMask, 𝔼 c : C,
      Pr[= true | loadBatch u (W R t) F (recycle (Recycle.encode (binaryEmbed s) A f) c)].toReal) -
      score (Tangent.Twin.fixed (W R t) m s) F| ≤
        Reduction.loss m R t (movement n r u B) + Recycle.cost r m (Fintype.card Vec) := by
  rw [← lifted_mask hq]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (mix_estimate (r := r) (ready u (W R t) F s)))
  exact uniform_average _ _ fun A ↦ uniform_average _ _ (compare_at hq R t F s A f B hf)

theorem real (hq : q = u*v) (R t : ℕ) (F : Reader) (s : Bits n)
    (χ : ProbComp V) (B : ℕ) (hb : ∀ z ∈ support χ, (mag z).natAbs ≤ B) :
    |score (Tangent.Twin.fixed χ r s) (liftTest u (W R t) F) -
      score (Tangent.Twin.fixed (W R t) m s) F| ≤
        Reduction.loss m R t (movement n r u B) + Recycle.cost r m (Fintype.card Vec) := by
  have ht : score (Tangent.Twin.fixed χ r s) (liftTest u (W R t) F) =
      expectation (ProbComp.sampleIID r χ) fun f ↦ 𝔼 A : SmallMask, 𝔼 c : C,
        Pr[= true | loadBatch u (W R t) F
          (recycle (Recycle.encode (binaryEmbed s) A f) c)].toReal := by
    simp only [score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,liftTest,
      PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    rw [← HelperEntropy.exchange]
    refine congrArg (expectation _) ?_
    funext f
    symm
    exact Fintype.expect_equiv rows _ _ fun _ ↦ rfl
  rw [ht,← expectation_const (ProbComp.sampleIID r χ) (score (Tangent.Twin.fixed (W R t) m s) F)]
  exact iid_average _ _ _ fun f hf ↦ estimate hq R t F s f B (fun j ↦ hb _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf j))

end

/-! ## Polynomial size of the lifted test -/

section

variable {q u v n m r : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Q" => ZMod q
local notation "Body" => Fin m → ZMod q
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Source" => BatchTranscript (ZMod v) n r
local notation "C" => Recycle.Coins r m
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "W" => UniformInterval.sample q

def gates (n r m w W' : ℕ) := (n+1)*m*W'*(r*adder w+adder W')

omit [NeZero q] [NeZero v] in
theorem wires {l w : ℕ} (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    (L : Low) (c : C) (f : Body) :
    Builds (batch v n r w)
      (pull (fun X : Source ↦ widen q L (Recycle.recycle X c) f) (batch q n m (l+w)))
      (gates n r m w (l+w)) := by
  have hp : q = 2^(l+w) := by rw [pow_add,← hu,← hv,hq]
  have h := recycled hv (input (n := n)) c
  rw [zero_add] at h
  have hs : BatchSize (batch v n r w) (l+w)
      (fun X : Source ↦ widen q L (Recycle.recycle X c) f) (r*adder w+adder (l+w)) := by
    constructor
    · intro i j
      exact (HelperEntropy.join_has hu hv hq (L.1 i j) (h.mask i j)).budget
        (Nat.le_add_right _ _)
    intro j
    exact (plus hp (HelperEntropy.join_has hu hv hq (L.2 j) (h.body j))
      (constant (f j))).budget (by omega)
  exact bundle hs

omit [NeZero v] in
theorem mixture {l w a : ℕ} (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    (χ : ProbComp Q) {F : Reader} (hf : Mixture (batch q n m (l+w)) F a) :
    Mixture (batch v n r w) (liftTest u χ F) (gates n r m w (l+w) + a) := by
  let P : ProbComp (C × Low × (Body)) := do
    let c ← $ᵗ C
    let L ← $ᵗ Low
    let f ← ProbComp.sampleIID m χ
    return (c,L,f)
  let H (p : C × Low × (Body)) (X : Source) := widen q p.2.1 (Recycle.recycle X p.1) p.2.2
  have he : (liftTest u χ F : Source → ProbComp Bool) =
      fun X ↦ P >>= fun p ↦ F (H p X) := by
    funext X
    simp only [liftTest,loadBatch,P,H,bind_assoc,LawfulMonad.pure_bind]
  rw [he]
  exact IntervalCover.Circuit.randomized P H F (fun p ↦ wires hu hv hq p.2.1 p.1 p.2.2) hf

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeResize
