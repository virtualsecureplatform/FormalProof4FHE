import FormalProof4FHE.LWE.GSWOneCircularNativeBlockRelease

/-! # Lifting and extending a short batch at a smaller modulus -/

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

/-! ## Lifting a short LWE batch to a larger power of two -/

section

variable {q u v n m r : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Q" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Mid" => BatchTranscript (ZMod v) n m
local notation "C" => Recycle.Coins r m
local notation "rows" => Recycle.rows
local notation "Vec" => Recycle.Vec v n
local notation "SmallBody" => Fin r → ZMod v
local notation "LargeMask" => Recycle.Table (Recycle.Vec v n) m
local notation "mag" => LatticeCrypto.centeredRepr

def merge (q : ℕ) (L : Low) (Y : Mid) : BatchTranscript (ZMod q) n m :=
  (HelperEntropy.join q L.1 Y.1,fun j ↦ ((L.2 j).val : ZMod q) + ↑(u*(Y.2 j).val))

def widen (q : ℕ) (L : Low) (Y : Mid) (f : Fin m → ZMod q) : BatchTranscript (ZMod q) n m :=
  ((merge q L Y).1,(merge q L Y).2 + f)

theorem card_batch : Fintype.card Raw = (q^m)^n * q^m := by
  rw [Fintype.card_prod,Fintype.card_congr (Recycle.rows (q := q)).symm]
  simp only [Recycle.Table,Recycle.Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  ring

theorem merge_bijective (hq : q = u * v) :
    Function.Bijective (fun p : Low × Mid ↦ merge q p.1 p.2) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro X
    obtain ⟨⟨A,B⟩,hm⟩ := (HelperEntropy.join_bijective hq).2 X.1
    refine ⟨((A,fun j ↦ ((X.2 j).val : U)),(B,fun j ↦ ((X.2 j).val / u : ℕ))),
      Prod.ext hm (funext fun j ↦ ?_)⟩
    have ht := (Nat.div_lt_iff_lt_mul (NeZero.pos u)).mpr
      (show (X.2 j).val < v*u from (X.2 j).val_lt.trans_eq (hq.trans (Nat.mul_comm _ _)))
    simp only [merge,ZMod.val_natCast,Nat.mod_eq_of_lt ht,← Nat.cast_add,Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  rw [Fintype.card_prod,card_batch,card_batch,card_batch,hq,mul_pow,mul_pow]
  ring

theorem widen_uniform (hq : q = u * v) (f : Body) (F : Raw → ℝ) :
    (𝔼 L : Low, 𝔼 Y : Mid, F (widen q L Y f)) = 𝔼 X, F X := by
  let E : Low × Mid ≃ Raw := (Equiv.ofBijective _ (merge_bijective hq)).trans
    (Equiv.addRight (0,f))
  have he := Fintype.expect_equiv E (fun p ↦ F (widen q p.1 p.2 f)) F fun p ↦ by
    simp only [E,Equiv.trans_apply,Equiv.ofBijective_apply,Equiv.coe_addRight,Prod.mk_add_mk,
      merge,widen,add_zero]
  rwa [NativePad.avg_prod (X := Low)] at he

def discrepancy (hq : q = u * v) (s : Bits n) (L : Low) (f : Fin m → V) : Body :=
  (fun j ↦ ((L.2 j).val : Q) + high hq (f j)) - binaryEmbed s ᵥ* HelperEntropy.low q L.1

omit [NeZero q] in
theorem phase (hq : q = u * v) (s : Bits n) (L : Low) (A : LargeMask) (f : Fin m → V) :
    merge q L (Recycle.encode (binaryEmbed s) A f) =
      (HelperEntropy.join q L.1 (rows A),
        (binaryEmbed s ᵥ* HelperEntropy.join q L.1 (rows A)) + discrepancy hq s L f) := by
  rw [HelperEntropy.body_join hq]
  refine Prod.ext rfl (funext fun j ↦ ?_)
  change ((L.2 j).val : Q) + high hq ((binaryEmbed s ᵥ* rows A) j + f j) = _
  simp only [discrepancy,Pi.add_apply,Pi.sub_apply,Function.comp_apply,map_add]
  abel

def movement (n r u B : ℕ) := u + u*(r*B) + n*u

theorem move_le (hq : q = u * v) (s : Bits n) (L : Low) (f : SmallBody) (B : ℕ)
    (hf : ∀ j, (mag (f j)).natAbs ≤ B) (c : C) (j : Fin m) :
    (mag (discrepancy hq s L (Recycle.mix f c) j)).natAbs ≤ movement n r u B := by
  rw [discrepancy,Pi.sub_apply]
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
      ((centeredRepr_natCast_natAbs_le _).trans (L.2 j).val_lt.le)
      ((HelperEntropy.high_bound hq _).trans (Nat.mul_le_mul_left _
        (Recycle.mix_bound f B hf c j))))) ?_)
  exact HelperEntropy.inner_bound s _ u (fun i j ↦
    (centeredRepr_natCast_natAbs_le _).trans (L.1 i j).val_lt.le) j

end

/-! ## Uniform columns after expansion and lifting -/

section

variable {q u v n m r : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Q" => ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Mid" => BatchTranscript (ZMod v) n m
local notation "Source" => BatchTranscript (ZMod v) n r
local notation "C" => Recycle.Coins r m
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool

open Recycle (pack recycle mix)

def loadBatch (u : ℕ) [NeZero u] (χ : ProbComp Q) (F : Reader) (Y : Mid) : ProbComp Bool := do
  let L ← $ᵗ BatchTranscript (ZMod u) n m
  let f ← ProbComp.sampleIID m χ
  F (widen q L Y f)

def liftTest (u : ℕ) [NeZero u] (χ : ProbComp Q) (F : Reader) (X : Source) : ProbComp Bool := do
  let c ← $ᵗ C
  loadBatch u χ F (recycle X c)

theorem mix_estimate {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [SampleableType G] (K : Recycle.Table G m → ProbComp Bool) :
    |(𝔼 A : Recycle.Table G r, 𝔼 c, Pr[= true | K (mix A c)].toReal) -
      𝔼 Y, Pr[= true | K Y].toReal| ≤ Recycle.cost r m (Fintype.card G) := by
  have hh := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Recycle.hash (r := r) (fun _ ↦ K))
  simpa only [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,Finset.expect_const Finset.univ_nonempty] using hh

theorem lift_fair (hq : q = u*v) (χ : ProbComp Q) (F : Reader) :
    (𝔼 Y : Mid, Pr[= true | loadBatch u χ F Y].toReal) = score ($ᵗ Raw) F := by
  simp only [score,loadBatch,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  simp_rw [← HelperEntropy.exchange (ProbComp.sampleIID m χ)]
  conv_lhs => arg 2; ext f; rw [Finset.expect_comm]
  simp_rw [widen_uniform hq _ (fun X ↦ Pr[= true | F X].toReal)]
  exact expectation_const _ _

theorem uniform (hq : q = u*v) (χ : ProbComp Q) (F : Reader) :
    |score ($ᵗ Source) (liftTest u χ F) - score ($ᵗ Raw) F| ≤
      Recycle.cost r m (Fintype.card (Recycle.Col v n)) := by
  rw [← lift_fair hq]
  simp only [score,liftTest,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  have he := mix_estimate (r := r) (fun A : Recycle.Table (Recycle.Col v n) m ↦
    loadBatch u χ F (pack A))
  simp only [Recycle.pack_mix] at he
  refine le_trans (le_of_eq (congrArg abs (congrArg₂ (· - ·) ?_ ?_))) he
  · symm
    exact Fintype.expect_equiv pack _ _ fun _ ↦ rfl
  symm
  exact Fintype.expect_equiv pack _ _ fun _ ↦ rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeResize
