import FormalProof4FHE.LWE.GSWOneCircularNativeResizeRelease

/-! # Recycling the low digits while retaining the full triangular table -/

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

/-! ## Keeping a complete table when reusing its low digits -/

section

variable {q u v p h n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h]
local notation "V" => ZMod v
local notation "P" => ZMod p
local notation "H" => ZMod h
local notation "Source" => BatchTranscript (ZMod p) n r
local notation "Base" => BatchTranscript (ZMod v) n r
local notation "Extra" => BatchTranscript (ZMod h) n r
local notation "C" => Recycle.Coins r m
local notation "Vec" => Recycle.Vec v n
local notation "SmallMask" => Recycle.Table (Recycle.Vec v n) r
local notation "InputMask" => Recycle.Table (Recycle.Vec p n) r
local notation "InputBody" => Fin r → ZMod p
local notation "ExtraMask" => Recycle.Table (Recycle.Vec h n) r

def down (v : ℕ) (X : Source) : BatchTranscript (ZMod v) n r :=
  (Matrix.of fun i j ↦ ((X.1 i j).val : ZMod v),fun j ↦ ((X.2 j).val : ZMod v))

def place (p : ℕ) (L : SmallMask) (A : ExtraMask) : Recycle.Table (Recycle.Vec p n) r :=
  rows.symm (HelperEntropy.join p (rows L) (rows A))

def low (hp : p = v*h) : P →+* V :=
  ZMod.castHom (show v ∣ p from ⟨h,hp⟩) V

omit [NeZero v] [NeZero h] in
theorem low_apply (hp : p = v*h) (x : P) : low hp x = (x.val : V) := by
  rw [low,ZMod.castHom_apply,ZMod.cast_eq_val]

omit [NeZero p] in
theorem low_join (hp : p = v*h) (x : V) (y : H) :
    low hp ((x.val:P) + ↑(v*y.val)) = x := by
  simp [map_add,Nat.cast_mul]

theorem down_merge (hp : p = v*h) (X : Base) (Y : Extra) :
    down v (merge p X Y) = X := by
  apply Prod.ext
  · ext i j
    exact (low_apply hp _).symm.trans (low_join hp (X.1 i j) (Y.1 i j))
  funext j
  exact (low_apply hp _).symm.trans (low_join hp (X.2 j) (Y.2 j))

theorem down_real (hp : p = v*h) (s : Bits n) (L : SmallMask) (A : ExtraMask) (f : InputBody) :
    down v (encode (binaryEmbed s) (place p L A) f) =
      encode (binaryEmbed s) L (low hp ∘ f) := by
  have he (i j) : low hp ((rows (place p L A)) i j) = rows L i j :=
    low_join hp (rows L i j) (rows A i j)
  apply Prod.ext
  · ext i j
    exact (low_apply hp _).symm.trans (he i j)
  funext j
  simp only [down,encode,Recycle.batch,Pi.add_apply,← low_apply hp,map_add,vecMul,dotProduct,
    map_sum,map_mul,he,Function.comp_apply]
  simp [binaryEmbed]

theorem split_masks (hp : p = v*h) (F : InputMask → ℝ) :
    (𝔼 A, F A) = 𝔼 X : ExtraMask, 𝔼 L : SmallMask, F (place p L X) := by
  rw [Finset.expect_comm]
  have hu := HelperEntropy.uniform hp (fun A ↦ F (rows.symm A))
  rw [← Fintype.expect_equiv rows F _ (fun _ ↦ rfl)] at hu
  rw [hu]
  symm
  refine Fintype.expect_equiv rows _ _ fun X ↦ ?_
  exact Fintype.expect_equiv rows _ _ fun _ ↦ rfl

theorem split_table (hp : p = v*h) (F : Source → ℝ) :
    (𝔼 X, F X) = 𝔼 Y : Extra, 𝔼 L : Base, F (merge p L Y) := by
  have he := Fintype.expect_equiv (Equiv.ofBijective _ (NativeResize.merge_bijective
    (n := n) (m := r) hp)) (fun x ↦ F (merge p x.1 x.2)) F (fun _ ↦ rfl)
  rw [← he,NativePad.avg_prod,Finset.expect_comm]

theorem mixed {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [SampleableType G] (K : Recycle.Table G r → Recycle.Table G m → ProbComp Bool) :
    |(𝔼 A, 𝔼 c : C, Pr[= true | K A (mix A c)].toReal) -
      𝔼 A, 𝔼 Y, Pr[= true | K A Y].toReal| ≤ Recycle.cost r m (Fintype.card G) := by
  have he := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (Recycle.hash K)
  simpa only [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card] using he

end

/-! ## The uniform branch with a table-dependent translation -/

section

variable {q u v p h n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h]
local notation "Q" => ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Source" => BatchTranscript (ZMod p) n r
local notation "Base" => BatchTranscript (ZMod v) n r
local notation "Extra" => BatchTranscript (ZMod h) n r
local notation "col" => Recycle.Col v n
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Shift" => BatchTranscript (ZMod p) n r → BatchTranscript (ZMod q) n m

def move (F : Reader) (Z : Raw) : Reader := fun X ↦ F (X + Z)

def test (u v : ℕ) [NeZero u] [NeZero v] (χ : ProbComp Q) (Z : Shift)
    (F : Reader) (X : Source) : ProbComp Bool :=
  liftTest u χ (move F (Z X)) (down v X)

theorem move_uniform (F : Reader) (z : Raw) :
    score ($ᵗ Raw) (move F z) = score ($ᵗ Raw) F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight z) _ _ (fun _ ↦ rfl)

theorem same_seed (hq : q = u*v) (χ : ProbComp Q) (F : Reader)
    (Z : Base → Raw) :
    |(𝔼 L : Base, Pr[= true | liftTest u χ (move F (Z L)) L].toReal) -
      score ($ᵗ Raw) F| ≤ Recycle.cost r m (Fintype.card col) := by
  let K := fun (A : Recycle.Table col r) (Y : Recycle.Table col m) ↦
    loadBatch u χ (move F (Z (pack A))) (pack Y)
  have hi (A : Recycle.Table col r) :
      (𝔼 Y, Pr[= true | K A Y].toReal) = score ($ᵗ Raw) F := by
    rw [← move_uniform F (Z (pack A)),← NativeResize.lift_fair hq χ]
    exact Fintype.expect_equiv pack _ _ fun _ ↦ rfl
  have hh := mixed K
  simp_rw [hi] at hh
  simp only [K,Recycle.pack_mix,Finset.expect_const Finset.univ_nonempty] at hh
  simp only [liftTest,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine le_trans (le_of_eq (congrArg abs (congrArg₂ (· - ·) ?_ rfl))) hh
  exact (Fintype.expect_equiv pack _ _ fun _ ↦ rfl).symm

theorem uniform (hp : p = v*h) (hq : q = u*v) (χ : ProbComp Q) (Z : Shift) (F : Reader) :
    |score ($ᵗ Source) (test u v χ Z F) - score ($ᵗ Raw) F| ≤
      Recycle.cost r m (Fintype.card col) := by
  conv_lhs =>
    arg 1
    lhs
    simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    rw [split_table hp]
  rw [← Finset.expect_const (ι := Extra) Finset.univ_nonempty (score ($ᵗ Raw) F)]
  refine uniform_average _ _ fun Y ↦ ?_
  simp only [test,down_merge hp]
  exact same_seed hq χ F (fun L ↦ Z (merge p L Y))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTriangle
