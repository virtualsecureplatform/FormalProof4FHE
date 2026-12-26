import FormalProof4FHE.LWE.GSWOneCircularNativeTriangleReal

/-! # Comparing a smaller quadratic table with the original fresh GSW key -/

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

/-! ## Restoring just the internal products in the lifted batch -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "P" => ZMod p
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (d.choose 2)
local notation "Body" => Fin (d.choose 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Batch" => BatchTranscript (ZMod q) d (errorCount g n pub)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "K" => Core.compiler e a g pub
local notation "G" => Restriction.internal e g pub
local notation "loss" => Reduction.loss (errorCount g n pub)
local notation "W" => UniformInterval.sample q
local notation "mag" => LatticeCrypto.centeredRepr

/-- Shift masks and bodies together using the table before truncation. -/
def correction (l : ℕ) (X : Tri) : Batch := translate (K (raiseBatch q l X))

noncomputable def realCost (v u d m R t B a : ℕ) [NeZero v] :=
  (Reduction.loss m R t (NativeResize.movement d (d.choose 2) u B) +
    Recycle.cost (d.choose 2) m (Fintype.card (Recycle.Vec v d))) + Reduction.loss m R t (2^a)

theorem point (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (F : Funs) (s : Bits d) (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ B) :
    |(𝔼 A : Mask, Pr[= true | test u v (W R t) (correction e g pub a l) F
      (encode (binaryEmbed s) A (f + Triangle.signal b s))].toReal) -
      score (Reduction.draw G R t s 0) F| ≤ realCost v u d M R t B a := by
  have he (i : Triangle.Index d) :
      (mag (low hp ((f + Triangle.signal (q := p) b s) i))).natAbs ≤ B := by
    rw [Pi.add_apply,map_add,low_signal hp s hb,add_zero]
    exact (low_small hp (f i)).trans (hf i)
  refine (abs_sub_le _ _ _).trans (add_le_add
    (real hp hq R t (correction e g pub a l) F s _ B he) ?_)
  rw [← Finset.expect_const (ι := Mask) Finset.univ_nonempty (score (Reduction.draw G R t s 0) F)]
  refine uniform_average _ _ fun A ↦ ?_
  unfold correction
  rw [raise_source hl s ha]
  refine compiled_bound K G R t F s _ (2^a) ?_
  apply Core.compile_bound _ _ _ _ _ _ _ _ hg hs
  exact fun i ↦ (HelperEntropy.high_bound hl _).trans (Nat.mul_le_mul_left _ (hf i))

theorem block (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (χ : ProbComp P) (hf : ∀ x ∈ support χ, (mag x).natAbs ≤ B) (F : Funs) :
    |score (Triangle.source b χ d) (test u v (W R t) (correction e g pub a l) F) -
      score (Core.block e g pub R t) F| ≤ realCost v u d M R t B a := by
  simp only [score,Triangle.source,Core.block,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun s ↦ ?_
  rw [← expectation_const (ProbComp.sampleIID N χ)
    (expectation (Reduction.draw G R t s 0) fun x ↦ Pr[= true | F x].toReal)]
  refine iid_average _ _ _ fun f h ↦ ?_
  have hy := point e g pub a hp hq hl ha hb hg R t B hs F s f
    (fun i ↦ hf _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f h i))
  simpa only [score,PartialSearch.event] using hy

end

/-! ## A finite bound for the full stored-key advantage -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "P" => ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Cost" => Recycle.cost (d.choose 2) (errorCount g n pub)
local notation "W" => UniformInterval.sample q
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Cols" => Recycle.Col v d

variable (D : Observer g n pub)

def reader (l u v : ℕ) [NeZero u] [NeZero v] (R t : ℕ) : Tri → ProbComp Bool :=
  test u v (W R t) (correction e g pub a l) (Restriction.reduce e g pub D)

/-- Distinguishing the small table from uniform after public processing. -/
noncomputable def gap (l u v : ℕ) [NeZero u] [NeZero v]
    (b R t : ℕ) (χ : ProbComp P) :=
  |score (Triangle.source b χ d) (reader e g pub a D l u v R t) -
    score ($ᵗ Tri) (reader e g pub a D l u v R t)|

theorem compare (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (χ : ProbComp P) (hf : ∀ x ∈ support χ, (mag x).natAbs ≤ B) :
    |advantage g n pub (W R t) D - gap e g pub a D l u v b R t χ| ≤
      realCost v u d M R t B a + (Cost (Fintype.card Cols) +
        |score (zero g n pub (W R t)) D - score (GSWOneCircular.ideal g n pub) D|) := by
  let T := reader (p := p) e g pub a D l u v R t
  let F := Restriction.reduce e g pub D
  have hr : |score (GSWOneCircular.real g n pub (W R t)) D -
      score (Triangle.source b χ d) T| ≤ realCost v u d M R t B a := by
    rw [abs_sub_comm]
    unfold score
    rw [← probOutput_congr rfl (Core.block_law e g pub R t D)]
    exact block e g pub a hp hq hl ha hb hg R t B hs χ hf F
  have hu : |score ($ᵗ Tri) T - score (GSWOneCircular.ideal g n pub) D| ≤
      Cost (Fintype.card Cols) := by
    unfold score
    rw [← probOutput_congr rfl (Core.uniform_law e g pub D)]
    exact uniform hp hq (W R t) (correction e g pub a l) F
  refine (SingleScale.compare_five _ (Triangle.source b χ d >>= T) (($ᵗ Tri) >>= T)
    (GSWOneCircular.ideal g n pub >>= D) _).trans (add_le_add hr (add_le_add hu le_rfl))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTriangle
