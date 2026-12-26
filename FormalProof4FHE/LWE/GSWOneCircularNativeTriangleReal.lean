import FormalProof4FHE.LWE.GSWOneCircularNativeTriangleDigits

/-! # Lifting the real table at a fixed binary secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeTriangle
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
open NativeResize (merge liftTest loadBatch ready)

/-! ## Reusing a table of low digits under a fixed secret -/

section

variable {q u v p h n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h]
local notation "Q" => ZMod q
local notation "V" => ZMod v
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Vec" => Recycle.Vec v n
local notation "SmallMask" => Recycle.Table (Recycle.Vec v n) r
local notation "InputMask" => Recycle.Table (Recycle.Vec p n) r
local notation "InputBody" => Fin r → ZMod p
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Shift" => BatchTranscript (ZMod p) n r → BatchTranscript (ZMod q) n m
local notation "W" => UniformInterval.sample q

theorem secret_seed (hq : q = u*v) (R t : ℕ) (F : Reader)
    (Z : SmallMask → Raw) (s : Bits n) (f : Fin r → V)
    (B : ℕ) (hf : ∀ j, (mag (f j)).natAbs ≤ B) :
    |(𝔼 A : SmallMask, Pr[= true | liftTest u (W R t) (move F (Z A))
      (encode (binaryEmbed s) A f)].toReal) -
      𝔼 A, score (Tangent.Twin.fixed (W R t) m s) (move F (Z A))| ≤
      Reduction.loss m R t (NativeResize.movement n r u B) +
        Recycle.cost r m (Fintype.card Vec) := by
  let K := fun (A : SmallMask) ↦ ready (v := v) u (W R t) (move F (Z A)) s
  have hh := mixed K
  simp only [K,NativeResize.lifted_mask hq] at hh
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hh)
  refine uniform_average _ _ fun A ↦ ?_
  rw [liftTest]
  simp only [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact uniform_average _ _ (NativeResize.compare_at hq R t (move F (Z A)) s A f B hf)

theorem real (hp : p = v*h) (hq : q = u*v) (R t : ℕ) (Z : Shift) (F : Reader)
    (s : Bits n) (f : InputBody) (B : ℕ) (hf : ∀ j, (mag (low hp (f j))).natAbs ≤ B) :
    |(𝔼 A : InputMask, Pr[= true | test u v (W R t) Z F (encode (binaryEmbed s) A f)].toReal) -
      𝔼 A, score (Tangent.Twin.fixed (W R t) m s) (move F (Z (encode (binaryEmbed s) A f)))| ≤
      Reduction.loss m R t (NativeResize.movement n r u B) +
        Recycle.cost r m (Fintype.card Vec) := by
  rw [split_masks hp,split_masks hp
    (fun A ↦ score (Tangent.Twin.fixed (W R t) m s) (move F (Z (encode (binaryEmbed s) A f))))]
  refine uniform_average _ _ fun X ↦ ?_
  simp only [test,down_real hp]
  exact secret_seed hq R t F (fun L ↦ Z (encode (binaryEmbed s) (place p L X) f)) s
    (low hp ∘ f) B hf

open GSWTranscriptCompiler

def translate (Z : Raw) : Raw := (-Z.1,Z.2)

theorem compiled (K : Compiler Q n r m) (G : Reduction.Target q n m)
    (R t : ℕ) (F : Reader) (s : Bits n) (X : BatchTranscript Q n r) :
    score (Tangent.Twin.fixed (W R t) m s) (move F (translate (K X))) =
      score (Reduction.draw G R t s (Reduction.residual K G (s,X,0))) F := by
  have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (Reduction.shifted K G R t s X 0) F
  unfold Extrapolate.score
  rw [← probOutput_congr rfl h]
  simp only [Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,NoiseFlooding.flood,simulate,
    move,translate,Prod.mk_add_mk,add_zero,sub_eq_add_neg]
  simp only [add_right_comm _ (K X).2]

theorem compiled_bound (K : Compiler Q n r m) (G : Reduction.Target q n m)
    (R t : ℕ) (F : Reader) (s : Bits n) (X : BatchTranscript Q n r) (T : ℕ)
    (ht : ¬ Reduction.bad K G T (s,X,0)) :
    |score (Tangent.Twin.fixed (W R t) m s) (move F (translate (K X))) -
      score (Reduction.draw G R t s 0) F| ≤ Reduction.loss m R t T := by
  rw [compiled K G]
  have hh := (tvDist_bind_right_le F _ _).trans (Reduction.good K G R t T _ ht)
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans hh

end

/-! ## The low and high parts of a triangular table -/

section

variable {q u v p h n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h]
local notation "Q" => ZMod q
local notation "V" => ZMod v
local notation "P" => ZMod p
local notation "Source" => BatchTranscript (ZMod p) n r
local notation "Vec" => Recycle.Vec v n
local notation "InputMask" => Recycle.Table (Recycle.Vec p n) r
local notation "InputBody" => Fin r → ZMod p
local notation "mag" => LatticeCrypto.centeredRepr

variable {l : ℕ} [NeZero l]

def raiseBatch (q l : ℕ) (X : Source) : BatchTranscript (ZMod q) n r :=
  merge q (0 : BatchTranscript (ZMod l) n r) X

omit [NeZero q] in
theorem raise_real (hl : q = l*p) (s : Bits n) (A : InputMask) (f : InputBody) :
    raiseBatch q l (encode (binaryEmbed s) A f) =
      encode (binaryEmbed s) (place q (0 : Recycle.Table (Recycle.Vec l n) r) A)
        (high hl ∘ f) := by
  apply Prod.ext
  · exact (Equiv.apply_symm_apply rows _).symm
  change (fun j ↦ ((0 : ZMod l).val : Q) +
    high hl ((binaryEmbed s ᵥ* rows A + f) j)) =
      binaryEmbed s ᵥ* rows (place q (0 : Recycle.Table (Recycle.Vec l n) r) A) + _
  rw [place,Equiv.apply_symm_apply,HelperEntropy.body_join hl]
  have he : HelperEntropy.low q (rows (0 : Recycle.Table (Recycle.Vec l n) r)) =
      (0 : Matrix (Fin n) (Fin r) Q) := by
    ext i j
    change ((0 : ZMod l).val : Q) = 0
    simp
  simp [he,Function.comp_def,Pi.add_def]

omit [NeZero l] [NeZero q] in
theorem high_nat (hl : q = l*p) (x : ℕ) :
    high hl (x : P) = ((l*x : ℕ) : Q) := by
  change ((l*(x:P).val : ℕ) : Q) = _
  rw [ZMod.val_natCast,← Nat.mul_mod_mul_left,← hl,ZMod.natCast_mod]

omit [NeZero l] [NeZero q] in
theorem high_signal (hl : q = l*p) (s : Bits n) {a b : ℕ} (ha : 2^a = l*2^b) :
    high hl ∘ Triangle.signal (q := p) b s = Triangle.signal (q := q) a s := by
  have he : high hl (2^b) = 2^a := by
    simpa only [← ha,Nat.cast_pow,Nat.cast_ofNat] using high_nat hl (2^b)
  funext j
  simp only [Triangle.signal,Function.comp_apply]
  split <;> simp [he]

omit [NeZero q] in
theorem raise_source (hl : q = l*p) (s : Bits n) {a b : ℕ} (ha : 2^a = l*2^b)
    (A : Recycle.Table (Recycle.Vec p n) (n.choose 2)) (f : Fin (n.choose 2) → P) :
    raiseBatch q l (encode (binaryEmbed s) A (f + Triangle.signal b s)) =
      encode (binaryEmbed s) (place q (0 : Recycle.Table (Recycle.Vec l n) (n.choose 2)) A)
        (high hl ∘ f + Triangle.signal a s) := by
  rw [raise_real hl,← high_signal hl s ha]
  simp [Function.comp_def,Pi.add_def]

omit [NeZero h] [NeZero p] in
theorem low_small (hp : p = v*h) (x : P) :
    (mag (low hp x)).natAbs ≤ (mag x).natAbs := by
  have he : low hp x = ((mag x : ℤ) : V) := by
    rw [← map_intCast (low hp),← LatticeCrypto.centeredRepr_intCast]
  rw [he]
  exact centeredRepr_intCast_natAbs_le _

omit [NeZero h] [NeZero p] [NeZero v] in
theorem low_signal (hp : p = v*h) (s : Bits n) {b : ℕ} (hb : v ∣ 2^b) (j : Triangle.Index n) :
    low hp (Triangle.signal (q := p) b s j) = 0 := by
  have he : (2:V)^b = 0 := by
    rw [← Nat.cast_ofNat (R := V) (n := 2),← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact hb
  have hz : low hp 2 = 2 := by rw [show (2:P) = 1 + 1 by norm_num,map_add,map_one]; norm_num
  simp only [Triangle.signal]
  split <;> simp [hz,he]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTriangle
