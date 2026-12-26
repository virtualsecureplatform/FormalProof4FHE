import FormalProof4FHE.LWE.GSWOneCircularDigitOffsetLaws

/-! # Generating the stored batch using source words at the native modulus -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairSample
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
open Recycle (encode)
open NativeResize (merge)
open NativeTriangle (low down split_table split_masks down_real down_merge place move
  compiled_bound translate low_signal low_small)
open DigitOffset (trial movementCost)

/-! ## Reusing low digits while keeping the whole source -/

section

variable {q u v p h z n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h] [NeZero z]
local notation "Q" => ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Source" => BatchTranscript (ZMod q) n r
local notation "Extra" => BatchTranscript (ZMod h) n r
local notation "col" => Recycle.Col v n
local notation "Vec" => Recycle.Vec v n
local notation "InputMask" => Recycle.Table (Recycle.Vec q n) r
local notation "InputBody" => Fin r → ZMod q
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Shift" => BatchTranscript (ZMod q) n r → BatchTranscript (ZMod q) n m
local notation "W" => UniformInterval.sample q

/-- Use the low p-residues for the seed, keeping all the input for Z. -/
def test (u p z v : ℕ) [NeZero u] [NeZero p] [NeZero z] [NeZero v] (χ : ProbComp Q)
    (Z : Shift) (F : Reader) (X : Source) : ProbComp Bool :=
  trial u z v χ (move F (Z X)) (down p X)

variable {j w : ℕ}

theorem real (hp : q = p*h) (hz : p = z*v) (hw : p = 2^w) (hj : z = 2^j)
    (hq : q = u*v) (R t : ℕ) (Z : Shift) (F : Reader)
    (s : Bits n) (f : InputBody) (B : ℕ) (hf : ∀ j, (mag (low hp (f j))).natAbs ≤ B) :
    |(𝔼 A : InputMask, Pr[= true | test u p z v (W R t) Z F (encode (binaryEmbed s) A f)].toReal) -
      𝔼 A, score (Tangent.Twin.fixed (W R t) m s) (move F (Z (encode (binaryEmbed s) A f)))| ≤
      Reduction.loss m R t (movementCost n r u B) +
        DigitMix.cost z r m (Fintype.card Vec) := by
  rw [split_masks hp,split_masks hp
    (fun A ↦ score (Tangent.Twin.fixed (W R t) m s) (move F (Z (encode (binaryEmbed s) A f))))]
  refine uniform_average _ _ fun X ↦ ?_
  simp only [test,down_real hp]
  exact DigitOffset.seed hz hw hj hq R t F (fun L ↦ Z (encode (binaryEmbed s) (place q L X) f)) s
    (low hp ∘ f) B hf

theorem uniform (hp : q = p*h) (hz : p = z*v) (hw : p = 2^w) (hj : z = 2^j)
    (hq : q = u*v) (χ : ProbComp Q) (Z : Shift) (F : Reader) :
    |score ($ᵗ Source) (test u p z v χ Z F) - score ($ᵗ Raw) F| ≤
      DigitMix.cost z r m (Fintype.card col) := by
  conv_lhs =>
    arg 1
    lhs
    simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    rw [split_table hp]
  rw [← Finset.expect_const (ι := Extra) Finset.univ_nonempty (score ($ᵗ Raw) F)]
  refine uniform_average _ _ fun Y ↦ ?_
  simp only [test,down_merge hp]
  exact DigitOffset.uniform hz hw hj hq χ F (fun L ↦ Z (merge q L Y))

end

/-! ## A direct comparison at one native modulus -/

section

variable {q p u v h z j w n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v]
  [NeZero h] [NeZero z]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "P" => ZMod q
local notation "Mask" => Recycle.Table (Recycle.Vec q d) (d.choose 2)
local notation "Body" => Fin (d.choose 2) → ZMod q
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "Batch" => BatchTranscript (ZMod q) d (errorCount g n pub)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "K" => Core.compiler e a g pub
local notation "G" => Restriction.internal e g pub
local notation "loss" => Reduction.loss (errorCount g n pub)
local notation "W" => UniformInterval.sample q
local notation "mag" => LatticeCrypto.centeredRepr

/-- Shift masks and bodies together using the table before truncation. -/
def correction (X : Tri) : Batch := translate (K X)

noncomputable def realCost (z v u d m R t B a : ℕ) [NeZero v] :=
  (Reduction.loss m R t (movementCost d (d.choose 2) u B) +
    DigitMix.cost z (d.choose 2) m (Fintype.card (Recycle.Vec v d))) + Reduction.loss m R t (2^a)

theorem point (hp : q = p*h) (hz : p = z*v) (hw : p = 2^w) (hj : z = 2^j)
    (hq : q = u*v) (hb : p ∣ 2^a) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * B ≤ 2^a)
    (F : Funs) (s : Bits d) (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ B) :
    |(𝔼 A : Mask, Pr[= true | test u p z v (W R t) (correction e g pub a) F
      (encode (binaryEmbed s) A (f + Triangle.signal a s))].toReal) -
      score (Reduction.draw G R t s 0) F| ≤ realCost z v u d M R t B a := by
  have he (i : Triangle.Index d) :
      (mag (low hp ((f + Triangle.signal (q := q) a s) i))).natAbs ≤ B := by
    rw [Pi.add_apply,map_add,low_signal hp s hb,add_zero]
    exact (low_small hp (f i)).trans (hf i)
  refine (abs_sub_le _ _ _).trans (add_le_add
    (real hp hz hw hj hq R t (correction e g pub a) F s _ B he) ?_)
  rw [← Finset.expect_const (ι := Mask) Finset.univ_nonempty (score (Reduction.draw G R t s 0) F)]
  refine uniform_average _ _ fun A ↦ ?_
  unfold correction
  refine compiled_bound K G R t F s _ (2^a) ?_
  exact Core.compile_bound _ _ _ _ _ _ _ _ hg hs hf

theorem block (hp : q = p*h) (hz : p = z*v) (hw : p = 2^w) (hj : z = 2^j)
    (hq : q = u*v) (hb : p ∣ 2^a) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * B ≤ 2^a)
    (χ : ProbComp P) (hf : ∀ x ∈ support χ, (mag x).natAbs ≤ B) (F : Funs) :
    |score (Triangle.source a χ d) (test u p z v (W R t) (correction e g pub a) F) -
      score (Core.block e g pub R t) F| ≤ realCost z v u d M R t B a := by
  simp only [score,Triangle.source,Core.block,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun s ↦ ?_
  rw [← expectation_const (ProbComp.sampleIID N χ)
    (expectation (Reduction.draw G R t s 0) fun x ↦ Pr[= true | F x].toReal)]
  refine iid_average _ _ _ fun f h ↦ ?_
  have hy := point e g pub a hp hz hw hj hq hb hg R t B hs F s f
    (fun i ↦ hf _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f h i))
  simpa only [score,PartialSearch.event] using hy

end

/-! ## A finite bound for the full stored-key advantage -/

section

variable {q p u v h z j w n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v]
  [NeZero h] [NeZero z]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "P" => ZMod q
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "Cost" => DigitMix.cost z (d.choose 2) (errorCount g n pub)
local notation "W" => UniformInterval.sample q
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Cols" => Recycle.Col v d

variable (D : Observer g n pub)

def reader (u p z v : ℕ) [NeZero u] [NeZero p] [NeZero z] [NeZero v]
    (R t : ℕ) : Tri → ProbComp Bool :=
  test u p z v (W R t) (correction e g pub a) (Restriction.reduce e g pub D)

/-- Distinguishing the small table from uniform after public processing. -/
noncomputable def gap (u p z v : ℕ) [NeZero u] [NeZero p] [NeZero z] [NeZero v]
    (R t : ℕ) (χ : ProbComp P) :=
  |score (Triangle.source a χ d) (reader e g pub a D u p z v R t) -
    score ($ᵗ Tri) (reader e g pub a D u p z v R t)|

theorem compare (hp : q = p*h) (hz : p = z*v) (hw : p = 2^w) (hj : z = 2^j)
    (hq : q = u*v) (hb : p ∣ 2^a) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * B ≤ 2^a)
    (χ : ProbComp P) (hf : ∀ x ∈ support χ, (mag x).natAbs ≤ B) :
    |advantage g n pub (W R t) D - gap e g pub a D u p z v R t χ| ≤
      realCost z v u d M R t B a + (Cost (Fintype.card Cols) +
        |score (zero g n pub (W R t)) D - score (GSWOneCircular.ideal g n pub) D|) := by
  let T := reader e g pub a D u p z v R t
  let F := Restriction.reduce e g pub D
  have hr : |score (GSWOneCircular.real g n pub (W R t)) D -
      score (Triangle.source a χ d) T| ≤ realCost z v u d M R t B a := by
    rw [abs_sub_comm]
    unfold score
    rw [← probOutput_congr rfl (Core.block_law e g pub R t D)]
    exact block e g pub a hp hz hw hj hq hb hg R t B hs χ hf F
  have hu : |score ($ᵗ Tri) T - score (GSWOneCircular.ideal g n pub) D| ≤
      Cost (Fintype.card Cols) := by
    unfold score
    rw [← probOutput_congr rfl (Core.uniform_law e g pub D)]
    exact uniform hp hz hw hj hq (W R t) (correction e g pub a) F
  refine (SingleScale.compare_five _ (Triangle.source a χ d >>= T) (($ᵗ Tri) >>= T)
    (GSWOneCircular.ideal g n pub >>= D) _).trans (add_le_add hr (add_le_add hu le_rfl))

end

end FormalProof4FHE.LWE.GSWOneCircular.PairSample
