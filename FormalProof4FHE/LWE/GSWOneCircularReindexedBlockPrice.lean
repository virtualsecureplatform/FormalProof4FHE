import FormalProof4FHE.LWE.GSWOneCircularReindexedBlockRates

/-! # Ordinary binary LWE at a polynomially related index -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ReindexedBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeResize (liftTest)
open FreeSet (aux)

open NativeSpread (SmallCost)
open Tangent.Clique.Direct.Flip.Original (size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)

open IntervalCover.Circuit.Gates.Decode (queryPoly)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

open FreeSet (index)

open NativeBlock (Price pad_gate pad_real pad_fair)
open NativeResize (liftTest gates)
open OuterLWE (padding)

/-! ## Lifting a fixed-secret measurement with fewer starting samples -/

section
variable (k j : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "T" => count j
local notation "d" => aux j
local notation "q" => modulus k
local notation "W" => width k
local notation "J" => FreeSet.index j
local notation "V" => modulus (FreeSet.index j)
local notation "w" => width (FreeSet.index j)
local notation "B" => narrowPrecision (FreeSet.index j)
local notation "η" => narrow (FreeSet.index j)
local notation "χ" => noise k
local notation "R" => radiusAt k
local notation "BigBatch" => BatchTranscript (ZMod (modulus k)) (aux j) (count k)
local notation "SmallBatch" => BatchTranscript (ZMod (modulus (FreeSet.index j))) (aux j) (count j)
local notation "Reader" => BatchTranscript (ZMod (modulus k)) (aux j) (count k) → ProbComp Bool
local notation "lifted" F:arg => NativeResize.liftTest (padding k (FreeSet.index j)) (noise k) F
local notation "budget" P:arg => Polynomial.eval k (NativeResize.overhead P)
theorem overhead (hj : j ≤ k) (P : Polynomial ℕ) {F : Reader}
    (hf : Mixture (batch q d M W) F (P.eval k)) :
    Mixture (batch V d T w) (lifted F) (budget P) := by
  have hd : d ≤ N := (IntervalTriangle.room j).trans (by rw [dim_formula,dim_formula]; gcongr)
  have ht := count_le k j hj
  have h : w ≤ W := (IntervalTriangle.widths j).2.2.trans
    (by unfold width; gcongr; exact Nat.succ_le_succ hj)
  have hh : Mixture (batch q d M (W-w+w)) F (P.eval k) := by rwa [Nat.sub_add_cancel h]
  have hm := NativeResize.mixture (r := T) (l := W-w) rfl (show V = 2^w by unfold modulus; rfl)
    (OuterLWE.split k ((FreeSet.below_outer j).trans hj)) χ hh
  rw [Nat.sub_add_cancel h] at hm
  have he : budget P = gates N M M W W + P.eval k := by
    simp only [NativeResize.overhead,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
    rfl
  have hg : gates d T M w W + P.eval k ≤ budget P := by
    rw [he]
    unfold gates adder
    gcongr
  obtain ⟨I,hI,p,f,hp,hs,hu,ha⟩ := hm
  exact ⟨I,hI,p,f,hp,hs,fun i ↦ (hu i).budget hg,ha⟩

noncomputable def deviation (F : Reader) (s : Bits d) :=
  |score (Tangent.Twin.fixed χ M s) F - score ($ᵗ BigBatch) F|

noncomputable def narrowGap (F : Reader) (s : Bits d) :=
  |score (Tangent.Twin.fixed η T s) (lifted F) - score ($ᵗ SmallBatch) (lifted F)|

theorem compare (hj : j ≤ k) (F : Reader) (s : Bits d) :
    deviation k j F s ≤ loss k j + narrowGap k j F s := by
  have hq := OuterLWE.split k ((FreeSet.below_outer j).trans hj)
  have hr := NativeResize.real (r := T) hq R (retries k) F s η B (narrow_support_bound J)
  have hu := NativeResize.uniform (r := T) hq χ F
  have ha : Fintype.card (Recycle.Vec V d) ≤ V^(d+1) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have hb : Fintype.card (Recycle.Col V d) ≤ V^(d+1) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ]
  rw [abs_sub_comm] at hr
  have ht := hr.trans (add_le_add le_rfl (hash k j ha))
  have ht' := hu.trans (hash k j hb)
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add ht
    ((abs_sub_le _ _ _).trans (add_le_add (le_refl (narrowGap k j F s)) ht'))) ?_)
  rw [← add_assoc,add_right_comm]
  exact add_le_add (preservation k j hj) le_rfl

end

/-! ## Price for an embedded short block -/

section
variable (k j : ℕ)
local notation "M" => count k
local notation "T" => count j
local notation "d" => aux j
local notation "q" => modulus k
local notation "W" => width k
local notation "V" => modulus (FreeSet.index j)
local notation "U" => padding k (FreeSet.index j)
local notation "w" => width (FreeSet.index j)
local notation "η" => narrow (FreeSet.index j)
local notation "χ" => noise k
local notation "Reader" => BatchTranscript (ZMod (modulus k)) (aux j) (count k) → ProbComp Bool
local notation "budget" P:arg => Polynomial.eval k (NativeResize.overhead P)
theorem selected (hj : j ≤ k) (P : Polynomial ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hc : SmallCost V d T w (budget P) η δ)
    {L : Type} [Fintype L] {l : ℕ} (hl : Fintype.card L ≤ l)
    (z : Bits d → L) (F : L → Reader) (hf : ∀ i, Mixture (batch q d M W) (F i) (P.eval k)) :
    (𝔼 s, deviation k j (F (z s)) s) ≤ loss k j + l * δ := by
  have hb := BlockLWE.labeled η z (fun i ↦ liftTest U χ (F i))
    (fun i ↦ overhead k j hj P (hf i)) hc
  refine (Finset.expect_le_expect (s := Finset.univ)
    (fun s _ ↦ compare k j hj (F (z s)) s)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hδ))

theorem finite (hj : j ≤ k) (P : Polynomial ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hc : SmallCost V d T w (budget (queryPoly P)) η δ) (l : ℕ) :
    Price k χ d (P.eval k) l (loss k j + l * δ) := by
  intro e b L _ hL z F hf
  have hh := selected k j hj (queryPoly P) hδ hc hL z (fun i ↦ NativeBlock.pad k e b (F i))
    (fun i ↦ pad_gate k e b _ P (hf i))
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) hh
  intro a _
  exact congrArg abs (congrArg₂ (· - ·) (pad_real k χ e b a (F (z a)))
    (pad_fair k e b (F (z a))))

end

/-! ## Conditional price at every polynomially related index -/

section
variable {a : ℕ} {f : ℕ → ℕ}
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem priced (h : Scale a f) (hl : regular) : IntervalDepth.Priced (aux ∘ f) := by
  intro P T
  let B := NativeResize.overhead (queryPoly P)
  obtain ⟨δ,hδ,he,hc⟩ := OuterLWE.uniform_cost _ _ hl (B.comp (Polynomial.X^a))
  let ε := fun i ↦ loss i (f i) + T.eval i * δ (f i)
  have he' : negligible (fun i ↦ ENNReal.ofReal (ε i)) :=
    negligible_ofReal_add (small h) (scaled T (preserve h he))
  refine ⟨fun i ↦ max (ε i) 0,by simpa using he',?_⟩
  filter_upwards [h] with i hi
  have ht : B.eval i ≤ (B.comp (Polynomial.X^a)).eval (f i) := by
    rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
    exact Mini.Remix.poly_mono _ hi.2
  refine ⟨le_max_right _ _,?_⟩
  intro e b L hL hv z F hf
  exact (finite i (f i) hi.1 P (hδ _) (fun g hg ↦ hc _ _ (hg.budget ht))
    (T.eval i) e b L hv z F hf).trans (le_max_left _ _)

theorem secure (h : Scale a f) (hl : regular) (P J : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, NativeTag.OnMasks i (F i) (P.eval i))
    (ht : ∀ᶠ i in atTop, ∃ T, aux (f i) ≤ T.card ∧ BodyLabels.Few i T (J.eval i) (F i)) :
    DigitSlice.Secure noise F :=
  OuterBlock.few (priced h hl) P J F hf ht

end

end FormalProof4FHE.LWE.GSWOneCircular.ReindexedBlock
