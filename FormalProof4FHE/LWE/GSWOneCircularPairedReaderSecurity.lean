import FormalProof4FHE.LWE.GSWOneCircularPairedReaderRank

/-! # A polynomial observer beyond both earlier rank thresholds -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedReader

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard Mixture Builds combine width)
open StoredParity.Circuit
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Parity (walsh emptyBits)
open NativeSpan (walsh_swap walsh_sq)
open DisplacedRank (low low_one column slot address primed primed_left primed_right)

/-! ## The original joint response matrix has maximal rank -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Pos" => Fin (dimension k)
local notation "pub" => publicSamples k
local notation "Obs" => HelperEntropy.Observation k
local notation "Tag" => stamp (native k) (publicSamples k)

open NativePad (field_public field_level mark_stamp markBatch mark message)
open NativeSpan (response responseRank)

theorem public_stamp (s : K) (A : Mask) (c : Fin pub) :
    column k c (A + (Tag s).1) = column k c A := by
  funext j
  simp only [column,← mark_stamp,markBatch,Matrix.add_apply,of_apply,
    NativePad.mark,field_public,add_zero]

theorem direct_stamp (s : K) (j : Pos) :
    low k ((Tag s).2 (direct k j)) = s j := by
  rw [← mark_stamp]
  change low k (NativePad.mark k (message k s) none (levelRow k (j,0) (start k))) = _
  simp only [NativePad.mark,field_level,Fin.cases_zero,ite_true,message,start,pow_zero,mul_one]
  cases h : s j <;> simp [binaryEmbed,h,low_zero,low_one]

def trial (c : Fin pub) (z : K) : Obs := (primed k c 0 (word k z),0)

theorem full_value {c d : Fin pub} (cd : c ≠ d) (z s : K) :
    values k c d ((trial k c z).1 + (Tag s).1) ((trial k c z).2 + (Tag s).2) =
      fun j ↦ s j && z j := by
  funext j
  simp only [trial,values,input,bits,public_stamp,primed_left,primed_right k cd,Pi.zero_apply,
    low_zero,low_word,zero_add,direct_stamp,Bool.false_and,Bool.xor_false,Bool.and_comm]

theorem full_eq {c d : Fin pub} (cd : c ≠ d) (z s : K) :
    2 * response k (reader k c d) (trial k c z) s = 1 + wave z s := by
  simp only [response,reader,unpack,GSWMixedStoredView.readView_storeTranscript,
    Prod.fst_add,Prod.snd_add,full_value k cd,even_eq]
  simp only [wave,walsh,Bool.true_and]

theorem full {c d : Fin pub} (cd : c ≠ d) :
    responseRank k (reader k c d) = 2^N := by
  let A := Matrix.of (response k (reader k c d))
  have h₀ : ∃ X, ∀ s, A X s = 1 := by
    refine ⟨trial k c emptyBits,fun s ↦ ?_⟩
    have he := full_eq k cd emptyBits s
    rw [wave_zero] at he
    change response k (reader k c d) _ _ = 1
    linarith
  have hw (z : K) : wave z ∈ Submodule.span ℝ (Set.range A.row) :=
    read_wave A h₀ ⟨trial k c z,1,by norm_num,fun s ↦ by rw [one_mul]; exact full_eq k cd z s⟩
  have he : Fintype.card (Bits N) = 2^N := by simp [Bits]
  rw [← he]
  exact le_antisymm (Matrix.rank_le_card_width A) (lower A id Function.injective_id hw)

end

/-! ## Compiling the two public selectors and the final parity -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "Pos" => Fin (dimension k)
local notation "pub" => publicSamples k
local notation "tag" => publicColumn (native k) (n := N) (p := pub)
local notation "raw" => unpack (native k) (publicSamples k) (n := N)
local notation "V" => StoredParity.Circuit.View k
local notation "Src" => StoredParity.Circuit.wires k
local notation "ALL" => (fun _ : Fin (dimension k) ↦ true)

open DisplacedRank (addr read_mask read_body mux)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
  (parity_gates)

theorem input_gates (c d : Fin pub) (i j : Pos) :
    Builds Src {(fun X ↦ input k i (bits k c (raw X).1) (bits k d (raw X).1)
      (raw X).1 (raw X).2 j)} 5 := by
  have h (u : Fin pub) (r : Pos) : Builds Src {fun X ↦ bits k u (raw X).1 r} 0 :=
    read_mask k r (tag u)
  have hm : Builds Src {fun X ↦ low k (slot k (raw X).1 j i)} 0 :=
    read_mask k i (levelRow k (j,i.succ) (start k))
  have hb := combine (h d j) (read_body k (direct k j)) Bool.and
  have hp := combine (h d j) (h d (other (pairs k) j)) (fun a b ↦ a && !b)
  exact combine hb (combine (combine (h c i) hp Bool.and) hm Bool.and) Bool.xor

theorem value_gates (c d : Fin pub) (j : Pos) :
    Builds Src {fun X ↦ values k c d (raw X).1 (raw X).2 j} (N * (N * (1+1) + 5 + 1 + 1)) :=
  mux k c (fun i X ↦ input k i (bits k c (raw X).1) (bits k d (raw X).1)
    (raw X).1 (raw X).2 j) (fun i ↦ input_gates k c d i j)

noncomputable def gateBound : Polynomial ℕ := size * (size * (size * (1+1) + 5 + 1 + 1) + 2) + 1

theorem even_not (u : K) : even k u = !decide (walsh u ALL = -1) := by
  rw [even,walsh_swap]
  rcases Parity.unit u ALL with h|h <;> norm_num [h]

theorem gate_size (c d : Fin pub) : Mixture Src (reader k c d) (gateBound.eval k) := by
  let U := fun X : V ↦ values k c d (raw X).1 (raw X).2
  have h := parity_gates U ALL (value_gates k c d) Finset.univ
  have he : Builds Src {fun X ↦ even k (U X)} (gateBound.eval k) := by
    simp only [gateBound,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
      Polynomial.eval_ofNat,size_eq,even_not,walsh]
    rw [Finset.card_univ,Fintype.card_fin] at h
    exact combine h (Builds.constant _ false) (fun x _ ↦ !x)
  exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ Y ↦ even k (U Y),
    by simp,by simp,fun _ ↦ he,fun _ ↦ by simp only [Fintype.sum_unique,one_mul]; rfl⟩

end

/-! ## The rank threshold and the original real versus zero game -/

section

open HelperEntropy (remaining)
open DisplacedRank (table)
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot square_bound)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem room : ∀ᶠ i in atTop, 3^((i+1)^5) ≤ NativeHints.budget i := by
  filter_upwards [HelperEntropy.projection_space 4] with i hi
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [NativeHints.budget,← pow_mul,← pow_mul,mul_comm ((i+1)^5),pow_mul]
  refine (Nat.pow_le_pow_left (show 3^4 ≤ 2^7 by decide) _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [remaining,dim_eq]
  omega

theorem secure (hl : Hard dimension) (c d : ∀ i, Fin (publicSamples i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i) (publicSamples i)
      (fresh i) (reader i (c i) (d i)))) := by
  refine AdviceRank.original hl gateBound (fun i ↦ reader i (c i) (d i))
    (fun i ↦ gate_size i _ _) (negligible_of_eventuallyLE ?_ negligible_zero)
  filter_upwards [room] with i hi
  have hh (b) : AdviceRank.Fits i (reader i (c i) (d i)) b := by
    refine ⟨Finset.univ,?_⟩
    rw [Finset.card_univ,Fintype.card_fin,Nat.sub_self,pow_zero,one_mul]
    exact (rank_upper i _ _ _ _).trans hi
  simp [AdviceRank.rare,AdviceRank.bad,hh]

theorem exceeds (c d : ∀ i, Fin (publicSamples i)) (hne : ∀ i, c i ≠ d i)
    (J : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ b T, cubic (atRoot i) ≤ T.card →
      J.eval i < (table i T (reader i (c i) (d i)) b).rank := by
  filter_upwards [eventually_small (scaled J DiscreteGaussianTail.half_pow_negligible)]
    with i hi
  have hj : J.eval i < 2^i := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)] at hi
    exact_mod_cast hi
  intro b T ht
  have hc : 4*(i+1) ≤ cubic (atRoot i) :=
    (square_bound i).trans ((Nat.pow_le_pow_left (Nat.le_succ _) 2).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 3)))
  exact hj.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show i ≤ (T.card-1)/2 by omega)).trans
      (rank_lower i T (Finset.card_pos.mp (by omega)) (hne i) b))

theorem excludes (c d : ∀ i, Fin (publicSamples i)) (hne : ∀ i, c i ≠ d i)
    (D : ℕ → ℕ) (hd : ∀ i, cubic (atRoot i) ≤ D i) :
    ¬DisplacedRank.Admits D (fun i ↦ reader i (c i) (d i)) := by
  rintro ⟨J,hJ⟩
  obtain ⟨i,hi,ht⟩ := ((eventually_small hJ).and (exceeds c d hne J)).exists
  have he (b) : ¬DisplacedRank.Fits i (D i) (J.eval i) (reader i (c i) (d i)) b := by
    rintro ⟨T,hT,hm⟩
    exact (ht b T ((hd i).trans hT)).not_ge hm
  simp [DisplacedRank.rare,DisplacedRank.bad,he] at hi

theorem exceeds_joint (c d : ∀ i, Fin (publicSamples i)) (hne : ∀ i, c i ≠ d i) :
    ∀ᶠ i in atTop,
      NativeHints.budget i < NativeSpan.responseRank i (reader i (c i) (d i)) := by
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [full i (hne i),NativeHints.budget,remaining]
  apply Nat.pow_lt_pow_right (by decide)
  have := dimension_ge i
  omega

/-- Both older rank hypotheses fail for this same family of small
observers. The larger rank allowance after fixing the bodies suffices. -/
theorem separation (hl : Hard dimension) :
    ∃ (f : ∀ i, ViewObserver i) (P : Polynomial ℕ), Small f P ∧
      (∀ᶠ i in atTop, NativeHints.budget i < NativeSpan.responseRank i (f i)) ∧
      ¬DisplacedRank.Admits (fun i ↦ cubic (atRoot i)) f ∧
      ¬DisplacedRank.Admits (fun i ↦ dimension (atRoot i)) f ∧
      negligible (fun i ↦ ENNReal.ofReal
        (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  let c : ∀ i, Fin (publicSamples i) := fun i ↦ ⟨0,by have := DisplacedRank.public_two i; omega⟩
  let d : ∀ i, Fin (publicSamples i) := fun i ↦ ⟨1,DisplacedRank.public_two i⟩
  have hne (i : ℕ) : c i ≠ d i := by simp [c,d]
  exact ⟨_,gateBound,fun i ↦ gate_size i (c i) (d i),exceeds_joint c d hne,
    excludes c d hne _ (fun _ ↦ le_rfl),excludes c d hne _ (fun _ ↦ fits _),secure hl c d⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedReader
