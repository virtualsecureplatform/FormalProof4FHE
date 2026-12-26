import FormalProof4FHE.LWE.GSWOneCircularNativePublicComparison

/-! # The first public response with all same-key controls retained -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePublic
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

/-! ## Replace exactly one stored public response -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "O" => StoredParity.Circuit.View k
local notation "loadView" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) (n := N)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "Q" => ZMod (modulus k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Ix" => Equiv.Perm (Fin (count k))
local notation "mark" => stamp (native k) (publicSamples k)
local notation "law" => run (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Complement (real_score)

def update (a : Fin pub) (X : Obs) (u : Q) : Obs :=
  (X.1,Function.update X.2 (row a) u)

/-- All controls, all masks and all other public bodies are genuine. -/
def random (a : Fin pub) : ProbComp O := do
  let X ← realView
  let u ← $ᵗ Q
  return save (update k a (loadView X) u)

noncomputable def advantageAt (a : Fin pub) (D : offer) :=
  |score realView D - score (random k a) D|

def lifted (π : Ix) (Z : Obs) (D : offer) : offer :=
  fun X ↦ D (save (permute π (loadView X) + Z))

theorem update_eq (a : Fin pub) (X : Obs) (u : Q) :
    update k a X (X.2 (row a) + u) = X + bump (row a) u := by
  refine Prod.ext (add_zero _).symm (funext fun j ↦ ?_)
  by_cases h : j = row a <;> simp [update,bump,h]

theorem random_score (a : Fin pub) (D : offer) :
    score (random k a) D =
      𝔼 u : Q, score realView (NativeShift.shifted k D (bump (row a) u)) := by
  simp only [random,score,NativeShift.shifted,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← HelperEntropy.exchange]
  refine congrArg (expectation _) (funext fun X ↦ ?_)
  symm
  refine Fintype.expect_equiv (Equiv.addLeft ((loadView X).2 (row a))) _ _ fun u ↦ ?_
  rw [Equiv.coe_addLeft,update_eq]

theorem lifted_eq (π : Ix) (Z : Obs) (D : offer) :
    liftObserver g N pub (lifted k π Z D) = move π Z (liftObserver g N pub D) := by
  funext X
  simp only [liftObserver,lifted,move,unpack,readView_storeTranscript]

theorem real_eq (D : offer) :
    score realView D = 𝔼 s, law s (mark s) (liftObserver g N pub D) :=
  real_score _ _ _ _

theorem ideal_eq (D : offer) :
    score uniformView D = score ($ᵗ Obs) (liftObserver g N pub D) := by
  simp only [score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind]
  rfl

theorem advantage_eq (a : Fin pub) (D : offer) :
    advantageAt k a D = |difference (fresh k) mark (row a) (liftObserver g N pub D)| := by
  rw [advantageAt,random_score]
  simp only [real_eq,difference,gap,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_comm (ι := Q)]
  simp only [run,liftObserver,NativeShift.shifted,unpack,readView_storeTranscript,add_assoc]

theorem finite (a : Fin pub) (D : offer) :
    ∃ (π : Ix) (Z : Obs), |score realView D - score uniformView D| ≤
      (2*(M:ℝ)) * advantageAt k a (lifted k π Z D) := by
  simp only [real_eq,ideal_eq,advantage_eq,lifted_eq]
  exact comparison (fresh k) mark (liftObserver g N pub D) (row a) (owner k)
    (correction k a) (correct k a)

end

/-! ## One permutation and one translation before the stored test -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "loadView" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) (n := N)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "Q" => ZMod (modulus k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Ix" => Equiv.Perm (Fin (count k))

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval queryCost)

theorem size (π : Ix) (Z : Obs) :
    BatchSize S W (fun x ↦ permute π (loadView x) + Z) (adder W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have h := NativeHints.load_size k
  constructor
  · intro i j
    exact (plus hq (h.mask i (π j)) (constant (Z.1 i j))).budget (by omega)
  intro j
  exact (plus hq (h.body (π j)) (constant (Z.2 j))).budget (by omega)

theorem gates (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k)) (π : Ix) (Z : Obs) :
    Mixture S (lifted k π Z D) ((queryPoly P).eval k) := by
  let G := fun X ↦ save (permute π (loadView X) + Z)
  have he : pull G S = pull (fun x ↦ permute π (loadView x) + Z) (HelperEntropy.signals k) := by
    unfold StoredParity.Circuit.wires stored pull G HelperEntropy.signals
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  obtain ⟨I,hI,p,f,hp,ht,hf,ha⟩ := hd
  refine ⟨I,hI,p,fun i ↦ f i ∘ G,hp,ht,?_,fun X ↦ ha (G X)⟩
  intro i
  have hr := (hf i).subst G
  rw [show pull G {f i} = {f i ∘ G} from Set.image_singleton,he] at hr
  rw [query_eval]
  exact ((bundle (size k π Z)).series hr).budget (Nat.le_succ _)

theorem reverse_bound (a : Fin pub) (D : offer) :
    ∃ Z : Obs, advantageAt k a D ≤ |score realView D - score uniformView D| +
      |score realView (NativeShift.shifted k D Z) - score uniformView (NativeShift.shifted k D Z)| := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ
    (fun x : Q ↦ |score realView (NativeShift.shifted k D (bump (row a) x)) -
      score uniformView D|) Finset.univ_nonempty
  refine ⟨bump (row a) u,?_⟩
  rw [advantageAt,random_score,NativeShift.shift_ideal]
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [abs_sub_comm]
  conv_lhs =>
    arg 1
    rhs
    rw [← Finset.expect_const (ι := Q) Finset.univ_nonempty (score uniformView D)]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty hu)

end

/-! ## Circular security is equivalent to hiding one fixed public response -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "one" => gap (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval queryCost)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

abbrev Index := ∀ i, Fin (publicSamples i)

def Secure (a : Index) := ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
  negligible (fun i ↦ ENNReal.ofReal (advantageAt i (a i) (D i)))

theorem real_to_ideal (a : Index) (h : Secure a)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal |score (real (native i) (dimension i)
      (publicSamples i) (fresh i)) (D i) - score (GSWOneCircular.ideal (native i)
        (dimension i) (publicSamples i)) (D i)|) := by
  choose π Z hz using fun i ↦ finite i (a i) (D i)
  have hs := h (queryPoly P) (fun i ↦ lifted i (π i) (Z i) (D i))
    (fun i ↦ gates i P (D i) (hd i) (π i) (Z i))
  refine negligible_of_le ?_ (scaled (2*rowPolynomial) hs)
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,rowPolynomial_eval,Nat.cast_mul,Nat.cast_ofNat]
  exact hz i

theorem circular_of_one (hl : Hard dimension) (a : Index) (h : Secure a) : Circular := by
  intro P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add
    (real_to_ideal a h P D hd) (NativeFlip.zero_to_ideal hl P D hd))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm (score (zero _ _ _ _) _)]
  exact abs_sub_le _ _ _

theorem one_of_circular (hl : Hard dimension) (hc : Circular) (a : Index) : Secure a := by
  intro P D hd
  choose Z hz using fun i ↦ reverse_bound i (a i) (D i)
  have hs := NativeFlip.real_to_ideal hl hc (queryPoly P)
    (fun i ↦ NativeShift.shifted i (D i) (Z i))
    (fun i ↦ NativeShift.shifted_gates i P (D i) (hd i) (Z i))
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hz i))
    (negligible_ofReal_add (NativeFlip.real_to_ideal hl hc P D hd) hs)

/-- Fix any one public row in advance. The other rows and the complete
self-key controls stay genuine in both branches of this game. -/
theorem circular_iff (hl : Hard dimension) (a : Index) : Circular ↔ Secure a :=
  ⟨fun hc ↦ one_of_circular hl hc a, circular_of_one hl a⟩

def first : Index := fun _ ↦ ⟨0,Nat.succ_pos _⟩

theorem circular_iff_first (hl : Hard dimension) : Circular ↔ Secure first :=
  circular_iff hl first

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePublic
