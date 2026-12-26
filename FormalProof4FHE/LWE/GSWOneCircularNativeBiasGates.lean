import FormalProof4FHE.LWE.GSWOneCircularNativeBiasCompare

/-! # Gate and parameter bounds for the transposed compression -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBias
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open BoundedMoment FiniteProduct
open Amplify (swapE pure_flag)
open PartialSearch (event)
variable {m n d r u v q : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "Seeds" => Fin m → Bits d × (Fin r → V) × (Fin r → V)
local notation "Raw" => BatchTranscript V d r

variable (ι : Fin n ↪ Fin r)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
variable [NeZero u] [NeZero q]
local notation "U" => ZMod u
local notation "Q" => ZMod q
local notation "Low" => Matrix (Fin n) (Fin m) U
local notation "Batch" => BatchTranscript Q n m

open Affine.Lossy.Gates (rowCost dotCost linear shifted)
variable {l w a : ℕ}
local notation "Source" => batch v d r w
local notation "Dest" => batch q n m (l+w)

theorem substitute_has (hv : v = 2^w) (j : Fin m) (x : Seeds) (i : Fin n) (b : Fin m) :
    Has Source w (fun Y ↦ window ι (replace j x Y) i b) (Affine.Lossy.Gates.rowCost d w) := by
  simp only [window,Matrix.of_apply,replace]
  by_cases h : b = j
  · simp only [h,ite_true]
    exact (input.body (ι i)).budget (Nat.zero_le _)
  simp only [ite_eq_right h]
  by_cases hl : b.val < j.val
  · simp only [ite_eq_left hl]
    exact Affine.Lossy.Gates.shifted hv (binaryEmbed (x b).1) (fun _ ↦ (x b).2.1) (fun _ ↦ constant _) (ι i)
  simp only [ite_eq_right hl]
  exact (constant _).budget (Nat.zero_le _)

theorem reduce_gates (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    (s : Bits n) {F : Batch → Bool} (hf : Builds Dest {F} a)
    (c : Low) (e : Fin m → Q) (j : Fin m) (x : Seeds) :
    Builds Source {reduction ι s F c e j x} (HelperEntropy.totalCost n d r m w (l+w) a) := by
  let A := fun Y : Raw ↦ HelperEntropy.join q c (window ι (replace j x Y))
  let X := fun Y ↦ (A Y,binaryEmbed s ᵥ* A Y + e)
  let b := r * (Affine.Lossy.Gates.rowCost d w + adder w)
  have hm (i : Fin n) (l' : Fin m) : Has Source (l+w) (fun Y ↦ A Y i l') b := by
    refine (join_has hu hv hq (c i l') (substitute_has ι hv j x i l')).budget ?_
    exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Fin.pos (ι i)))
  have hp : q = 2^(l+w) := by rw [pow_add,← hu,← hv,hq]
  have hb : BatchSize Source (l+w) X (b + dotCost n (l+w) b + adder (l+w)) := by
    constructor
    · intro i l'
      exact (hm i l').budget (by omega)
    · intro l'
      exact (plus hp (Affine.Lossy.Gates.linear hp A hm (binaryEmbed s) l') (constant (e l'))).budget (by omega)
  simpa only [pull,Set.image_singleton] using! (bundle hb).series (hf.subst X)

end

/-! ## Native parameter bounds for the transposed compression -/

section

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k

open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "idx" => atRoot k
local notation "D" => dimension (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)
local notation "Src" => HelperEntropy.signals k

theorem available : N + 1 ≤ R := by
  have hx := square_bound k
  have ht : k+1 ≤ (idx+1)^2 :=
    le_trans (by omega : k+1 ≤ idx^2) (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have hw : 0 < width idx := by unfold width scale; positivity
  exact (Nat.le_mul_of_pos_left (N+1) hw).trans
    ((Nat.le_add_right _ _).trans (Amplify.capacity k ht))

def takeRows : Fin N ↪ Fin R :=
  Fin.castLEEmb ((Nat.le_succ _).trans (available k))

def movement (i : ℕ) :=
  radiusCost (dimension i) (dimension (atRoot i)) (padding i) (narrowPrecision (atRoot i))

theorem movement_le (hk : idx ≤ k) : movement k ≤ displacement k := by
  have hd : D ≤ N := by simpa only [size_eq] using poly_mono size hk
  have hn : 0 < narrowPrecision idx := by unfold narrowPrecision scale; positivity
  have hr : 2 ≤ R := by have := dimension_ge k; have := available k; omega
  unfold movement radiusCost displacement magnitude
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.mul_le_mul_right _ hr)
  rw [two_mul]
  exact Nat.add_le_add le_rfl (hd.trans (Nat.le_mul_of_pos_right _ hn))

noncomputable def tax (i : ℕ) :=
  Reduction.loss (count i) (wideRadius i) (retries i) (movement i)

theorem tax_small : negligible (fun j ↦ ENNReal.ofReal (tax j)) := by
  let f (j : ℕ) := if atRoot j ≤ j then movement j else 0
  have hb (j : ℕ) : f j ≤ (HelperEntropy.price.eval j + 1) *
      (narrowPrecision j + GSWOneCircular.weight j) := by
    unfold f
    split
    · exact (movement_le j (by assumption)).trans (displacement_le j (by assumption))
    · exact Nat.zero_le _
  refine negligible_of_eventuallyLE ?_ (Mask.Transport.Flood.loss_negligible f HelperEntropy.price hb)
  filter_upwards [smaller] with j hj
  simp only [f,tax,ite_eq_left hj,le_refl]

noncomputable def fixedPoint (hk : idx ≤ k) (s : Ks) (F : Obs → Bool) :=
  NativeBias.point (takeRows k) (modulus_split k hk) D (fresh k) (narrow idx) s F

theorem compile (P : Polynomial ℕ) (hk : idx ≤ k) (s : Ks) {F : Obs → Bool}
    (hf : Builds Src {F} (P.eval k)) (c : Low) (e : Fin M → Q) (j : Fin M) (x : Seeds) :
    Builds (inputs dimension idx) {reduction (takeRows k) s F c e j x}
      (((HelperEntropy.work P).comp (Polynomial.X^2)).eval idx) := by
  have hw : width idx ≤ width k := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have ht := reduce_gates (takeRows k) (l := width k - width idx) (w := width idx)
    rfl (show modulus idx = 2^width idx by unfold modulus; rfl) (modulus_split k hk)
    s (F := F) (a := P.eval k) (by rw [Nat.sub_add_cancel hw]; exact hf) c e j x
  rw [Nat.sub_add_cancel hw] at ht
  exact ht.budget (work_bound k P hk)

theorem comparison (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hi : atRoot i ≤ i) (s : Bits (dimension i))
        (F : HelperEntropy.Observation i → Bool),
        Builds (HelperEntropy.signals i) {F} (P.eval i) →
          |fixed i s F - fixedPoint i hi s F| ≤ ε i := by
  let J := (HelperEntropy.work P).comp (Polynomial.X^2)
  choose G hg hm using fun j ↦ Amplify.best_circuit j dimension (J.eval j)
  let δ (j : ℕ) := cost dimension (atRoot j) (G (atRoot j))
  have hδ : negligible (fun i ↦ ENNReal.ofReal ((count i : ℝ) * δ i)) := by
    simpa only [rowPolynomial_eval] using scaled rowPolynomial (index_negligible (hl J G hg))
  refine ⟨_,negligible_ofReal_add hδ tax_small,?_⟩
  filter_upwards with i
  intro hi s F hf
  refine finite (takeRows i) (modulus_split i hi) (wideRadius i) (retries i)
    (narrowPrecision (atRoot i)) _ (narrow_support_bound (atRoot i)) s F ?_
  intro c e j x
  exact hm (atRoot i) _ (compile i P hi s hf c e j x)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBias
