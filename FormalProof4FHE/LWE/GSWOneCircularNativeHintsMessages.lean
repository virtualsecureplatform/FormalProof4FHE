import FormalProof4FHE.LWE.GSWOneCircularNativeHintsComparison
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedEndpoint

/-! # Stored batches translated by a function of the hint -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHints
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k

open Mini.Remix.Roll.Wet.Public (uniformRate)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe observe_mark observe_blank
  accepted zero_bound toZero difference discrepancy blank original)
open Tangent.Clique.Direct.Complement (zero_score real_score)
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "O" => StoredParity.Circuit.View k

def translated (s : Ks) (z : Obs) : ProbComp O :=
  (fun X ↦ save (X+z)) <$> Tangent.Twin.fixed (fresh k) M s

def read (d : O → Bool) (z : Obs) : Obs → Bool :=
  fun X ↦ d (save (X+z))

theorem read_gates (P : Polynomial ℕ) (d : O → Bool) (hd : Builds S {d} (P.eval k)) (z : Obs) :
    Builds (signals k) {read k d z} ((queryPoly P).eval k) := by
  let X := fun Y : Obs ↦ Y + z
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hx : BatchSize (signals k) W X (adder W) := by
    constructor
    · intro i j
      exact (plus hq (input.mask i j) (constant (z.1 i j))).budget (by omega)
    · intro j
      exact (plus hq (input.body j) (constant (z.2 j))).budget (by omega)
  let G := fun Y ↦ save (X Y)
  have hp : pull G S = pull X (signals k) := by
    unfold StoredParity.Circuit.wires stored pull G signals
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  have h := hd.subst G
  rw [hp,show pull G {d} = {read k d z} from Set.image_singleton] at h
  rw [query_eval]
  exact ((bundle hx).series h).budget (Nat.le_succ _)

theorem read_fixed (d : O → Bool) (z : Obs) (s : Ks) :
    Extrapolate.score (translated k s z) (fun X ↦ pure (d X)) =
      fixed k s (read k d z) := by
  simp only [Extrapolate.score,translated,Tangent.Twin.fixed,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,PartialSearch.event,Amplify.pure_flag,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rfl

theorem read_uniform (d : O → Bool) (z : Obs) :
    Extrapolate.score (GSWOneCircular.ideal g N pub) (fun X ↦ pure (d X)) =
      uniformRate (read k d z) := by
  rw [uniform_eq]
  simp only [Extrapolate.score,GSWOneCircular.ideal,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,PartialSearch.event,Amplify.pure_flag,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact (Fintype.expect_equiv (Equiv.addRight z) (fun X ↦ flag (read k d z X = true))
    (fun X ↦ flag (d (save X) = true)) (fun _ ↦ rfl)).symm

theorem as_message (d : ViewObserver k) (s t : Ks) :
    observe k d s t = Extrapolate.score (translated k s (stamp g pub t)) d := by
  rw [observe_mark]
  simp only [Extrapolate.score,translated,map_eq_bind_pure_comp,Function.comp_def,bind_assoc]
  rfl

/-! ## Fresh GSW control messages chosen from a large family of hints -/

theorem stored_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], 2 * Fintype.card L ≤ NativeHints.budget i →
        ∀ (a : Bits (dimension i) → L) (z : L → HelperEntropy.Observation i)
          (d : L → ViewObserver i),
        (∀ l, Mixture (StoredParity.Circuit.wires i) (d l) (P.eval i)) →
        (𝔼 s, |Extrapolate.score (translated i s (z (a s))) (d (a s)) -
          Extrapolate.score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i))
            (d (a s))|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := absolute hl (queryPoly P)
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro L _ ht a z d hd
  obtain ⟨f,hf,hm⟩ := for_labels a d hd (fun l s ↦ translated i s (z l))
    (fun _ _ ↦ GSWOneCircular.ideal (native i) (dimension i) (publicSamples i))
  refine hm.trans ?_
  have ha := hi L ht a (fun l ↦ read i (f l) (z l))
    (fun s ↦ read_gates i P _ (hf (a s)) _)
  simp only [read_fixed]
  exact (le_of_eq (Finset.expect_congr rfl (fun s _ ↦
    congrArg (fun v ↦ |fixed i s (read i (f (a s)) (z (a s))) - v|)
      (read_uniform i (f (a s)) (z (a s)))))).trans ha

/-- Choose the two entire control messages and the observer from the
same label of the secret. All same-key public rows remain available. -/
theorem fresh_messages (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], 2 * Fintype.card L ≤ NativeHints.budget i →
        ∀ (a : Bits (dimension i) → L) (u v : L → Bits (dimension i))
          (d : L → ViewObserver i),
        (∀ l, Mixture (StoredParity.Circuit.wires i) (d l) (P.eval i)) →
        (𝔼 s, |observe i (d (a s)) s (u (a s)) - observe i (d (a s)) s (v (a s))|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := stored_bound hl P
  refine ⟨_,negligible_ofReal_add he he,?_⟩
  filter_upwards [h] with i hi
  intro L _ ht a u v d hd
  let F := fun (w : L → Bits (dimension i)) l ↦ stamp (native i) (publicSamples i) (w l)
  refine le_trans ?_ (add_le_add (hi L ht a (F u) d hd) (hi L ht a (F v) d hd))
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [as_message,as_message]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

/-! ## Genuine secret bits in a fresh GSW key with some controls set to zero -/

def reserve (i : ℕ) := width (atRoot i) * dimension (atRoot i) + i + 1

abbrev Label (T : Finset (Fin N)) := (↥(Tᶜ : Finset (Fin N))) → Bool

def record (T : Finset (Fin N)) (s : Ks) : Label k T := fun i ↦ s i.val

def restore (T : Finset (Fin N)) (l : Label k T) : Ks :=
  fun i ↦ if h : i ∈ T then false else l ⟨i,Finset.mem_compl.mpr h⟩

theorem outside (T : Finset (Fin N)) (s : Ks) {i : Fin N} (hi : i ∉ T) :
    restore k T (record k T s) i = s i := by
  simp [restore,record,hi]

theorem inside (T : Finset (Fin N)) (s : Ks) {i : Fin N} (hi : i ∈ T) :
    restore k T (record k T s) i = false := by
  simp [restore,hi]

theorem labels_fit (T : Finset (Fin N)) (ht : reserve k ≤ T.card) :
    2 * Fintype.card (Label k T) ≤ NativeHints.budget k := by
  have hn := Finset.card_le_univ T
  simp only [Fintype.card_fin] at hn
  simp only [Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Finset.card_compl,
    Fintype.card_fin,← pow_succ',NativeHints.budget,remaining]
  apply Nat.pow_le_pow_right (by decide)
  unfold reserve at ht
  omega

theorem partial_secure (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (T : ∀ i, Finset (Fin (dimension i)))
    (hT : ∀ᶠ i in atTop, reserve i ≤ (T i).card) :
    negligible (fun i ↦ ENNReal.ofReal
      (toZero i (d i) (restore i (T i) ∘ record i (T i)))) := by
  obtain ⟨ε,he,h⟩ := fresh_messages hl P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hT] with i hi ht
  apply ENNReal.ofReal_le_ofReal
  exact (zero_bound i (d i) _).trans (hi _ (labels_fit i _ ht) (record i (T i))
    (restore i (T i)) (fun _ ↦ blank i) (fun _ ↦ d i) (fun _ ↦ hd i))

end FormalProof4FHE.LWE.GSWOneCircular.NativeHints
