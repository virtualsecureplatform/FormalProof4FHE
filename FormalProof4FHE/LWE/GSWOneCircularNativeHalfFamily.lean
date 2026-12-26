import FormalProof4FHE.LWE.GSWOneCircularNativeHalfIterate

/-! # Circular security and the highest bit of the first public response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHalf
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
open NativePublic (bump)

/-! ## Flipping the most significant bit on the actual stored public row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "loadView" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) (n := N)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "mark" => stamp (native k) (publicSamples k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval queryCost)

open NativePublic (Index)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "q" => modulus k
local notation "highBit" => ((modulus k / 2 : ℕ) : ZMod (modulus k))
local notation "R" => wideRadius k
local notation "t" => retries k
local notation "big" => HelperEntropy.signals k
local notation "Test" => HelperEntropy.Observation k → ProbComp Bool
local notation "costAt" => cost (dimension k) (count k) (width k)
local notation "δ" => loss (wideRadius k) (retries k) (dimension k)

/-- Both branches start with the genuine stored key. Add q/2 to
the chosen public response in the second branch. -/
def flip (a : Fin pub) (D : offer) :=
  NativeShift.shifted k D (bump (row a) highBit)

noncomputable def gap (a : Fin pub) (D : offer) :=
  |score realView D - score realView (flip k a D)|

def Secure (a : Index) := ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
  negligible (fun i ↦ ENNReal.ofReal (gap i (a i) (D i)))

theorem public_clean (a : Fin pub) (s : Ks) : clean (row a) (mark s) := by
  simp [clean,← NativePad.mark_stamp,NativePad.markBatch,NativePad.mark,NativePad.field_public]

def storeTest (F : Test) : offer := fun X ↦ F (loadView X)

theorem store_size (F : Test) {r : ℕ} (hf : Mixture big F r) :
    Mixture S (storeTest k F) r := by
  obtain ⟨I,hI,p,f,hp,ht,hf,he⟩ := hf
  refine ⟨I,hI,p,fun i ↦ f i ∘ loadView,hp,ht,?_,fun X ↦ he _⟩
  intro i
  have h := (hf i).subst loadView
  rw [show pull loadView {f i} = {f i ∘ loadView} from Set.image_singleton] at h
  exact h

theorem store_gap (a : Fin pub) (F : Test) :
    gap k a (storeTest k F) = distance R t mark F (row a) highBit := by
  have h₁ : liftObserver g N pub (storeTest k F) = F := by
    funext X
    simp only [liftObserver,storeTest,unpack,readView_storeTranscript]
  have h₂ : liftObserver g N pub (flip k a (storeTest k F)) = after F (row a) highBit := by
    funext X
    simp only [liftObserver,flip,NativeShift.shifted,storeTest,after,unpack,readView_storeTranscript]
  simp only [gap,NativePublic.real_eq,h₁,h₂]
  rfl

noncomputable def budget (P : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  w*((size+1)*rowPolynomial*w*(u+u))+queryPoly P

theorem budget_eval (P : Polynomial ℕ) :
    (budget P).eval k = W*costAt + (queryPoly P).eval k := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
  rfl

theorem stored_preserving (a : Fin pub) (P : Polynomial ℕ) (D : offer)
    (hd : Mixture S D (P.eval k)) (I : (Test) → Prop)
    (hI : ∀ F, I F → I (applyStep R (row a) F))
    (hA : ∀ F u, I F → I (after F (row a) u)) (hD : I (liftObserver g N pub D)) :
    ∃ G : offer, I (liftObserver g N pub G) ∧ Mixture S G ((budget P).eval k) ∧
      NativePublic.advantageAt k a D ≤ (W:ℝ) * (gap k a G + 2*δ) := by
  have hh : Mixture big (liftObserver g N pub D) ((queryPoly P).eval k) := by
    rw [show liftObserver g N pub D = NativeResize.query k D 0 by
      funext X
      simp only [liftObserver,NativeResize.query,add_zero]]
    exact NativeResize.query_gate k D P hd 0
  obtain ⟨F,hF,hf,he⟩ := finite_preserving R t (show q = 2^W by unfold modulus; rfl)
    (by unfold width scale; positivity) (row a) mark (public_clean k a) _ hh I hI hA hD
  refine ⟨storeTest k F,?_,?_,?_⟩
  · have hh : liftObserver g N pub (storeTest k F) = F := by
      funext X
      simp only [liftObserver,storeTest,unpack,readView_storeTranscript]
    rwa [hh]
  · rw [budget_eval]
    exact store_size k F hf
  rw [NativePublic.advantage_eq,store_gap]
  exact he

theorem stored (a : Fin pub) (P : Polynomial ℕ) (D : offer)
    (hd : Mixture S D (P.eval k)) :
    ∃ G : offer, Mixture S G ((budget P).eval k) ∧
      NativePublic.advantageAt k a D ≤ (W:ℝ) * (gap k a G + 2*δ) := by
  obtain ⟨G,_,hG⟩ := stored_preserving k a P D hd (fun _ ↦ True)
    (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial) trivial
  exact ⟨G,hG⟩

end

/-! ## The highest bit of one fixed public response -/

section

variable (k : ℕ)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval queryCost)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativePublic (Index)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "q" => modulus k

theorem loss_small : negligible (fun i ↦ ENNReal.ofReal
    (loss (wideRadius i) (retries i) (dimension i))) := by
  have hh : ∀ i, dimension i + 1 ≤
      (size.eval i + 1) * (narrowPrecision i + GSWOneCircular.weight i) := by
    intro i
    rw [size_eq]
    exact Nat.le_mul_of_pos_right _ (by unfold narrowPrecision scale; positivity)
  refine negligible_of_le ?_
    (Mask.Transport.Flood.loss_negligible (fun i ↦ dimension i + 1) size hh)
  intro i
  apply ENNReal.ofReal_le_ofReal
  unfold loss Reduction.loss
  rw [Nat.cast_add,Nat.cast_one]
  refine le_mul_of_one_le_left (by positivity) ?_
  have h : 0 < count i := Fin.pos (publicColumn (native i)
    (n := dimension i) (NativePublic.first i))
  exact_mod_cast h

theorem response_of_bit (a : Index) (h : Secure a) : NativePublic.Secure a := by
  intro P D hd
  choose G hg he using fun i ↦ stored i (a i) P (D i) (hd i)
  have ht := scaled ((Polynomial.X+1)^2)
    (negligible_ofReal_add (h (budget P) G hg) (negligible_ofReal_add loss_small loss_small))
  refine negligible_of_le ?_ ht
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,← two_mul]
  exact he i

theorem bit_of_circular (hl : Hard dimension) (hc : Circular) (a : Index) : Secure a := by
  intro P D hd
  have hh : Small (fun i ↦ flip i (a i) (D i)) (queryPoly P) :=
    fun i ↦ NativeShift.shifted_gates i P _ (hd i) _
  refine negligible_of_le ?_ (negligible_ofReal_add
    (NativeFlip.real_to_ideal hl hc P D hd) (NativeFlip.real_to_ideal hl hc _ _ hh))
  intro i
  apply ENNReal.ofReal_le_ofReal
  unfold gap flip
  rw [NativeShift.shift_ideal,abs_sub_comm (score _ (NativeShift.shifted _ _ _))]
  exact abs_sub_le _ _ _

theorem circular_iff (hl : Hard dimension) (a : Index) : Circular ↔ Secure a :=
  ⟨fun hc ↦ bit_of_circular hl hc a,
    fun h ↦ NativePublic.circular_of_one hl a (response_of_bit a h)⟩

/-- The first public response changes by exactly q/2. The other entries
are identical in both experiments, including every GSW control. -/
theorem circular_iff_first (hl : Hard dimension) : Circular ↔ Secure NativePublic.first :=
  circular_iff hl _

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHalf
