import FormalProof4FHE.LWE.GSWOneCircularRowSwapInstall

/-! # Testing a block of paired rows with a short label -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowSwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open WordSwap (Apart side opposite)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

/-! ## Circuits for predetermined row orders -/

section

variable {n m u q r b k w : ℕ}
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Sel" => Fin u ↪ Fin n
local notation "Tickets" => Bits u

variable {l : ℕ}

local notation "gateSet" => batch q u m w

theorem pack_size (hq : q = 2^w) (s : K) (e f : Sel) (h : Apart e f)
    (A : Mask) (v : Body) (x : Tickets) :
    BatchSize gateSet w (pack s e f A v x) (adder w) := by
  constructor
  · intro i j
    change Has gateSet w (fun Y ↦ place e f A Y.1 x i j) _
    by_cases hi : ∃ a, i = e a
    · obtain ⟨a,rfl⟩ := hi
      simp only [first e f h]
      cases hz : x a with
      | false =>
        simp only [Bool.false_eq_true,ite_false,add_zero]
        exact (constant _).budget (Nat.zero_le _)
      | true =>
        simp only [ite_true]
        exact (plus hq (constant (A (e a) j)) (input.mask a j)).budget (by omega)
    by_cases ht : ∃ a, i = f a
    · obtain ⟨a,rfl⟩ := ht
      simp only [second e f h]
      cases hz : x a with
      | true =>
        simp only [ite_true,add_zero]
        exact (constant _).budget (Nat.zero_le _)
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        exact (plus hq (constant (A (e a) j)) (input.mask a j)).budget (by omega)
    have hh (a) := And.intro (not_exists.mp hi a) (not_exists.mp ht a)
    simp only [other e f _ _ x i hh]
    exact (constant _).budget (Nat.zero_le _)
  intro j
  exact (plus hq (input.body j) (constant ((binaryEmbed s ᵥ* A + v) j))).budget (by omega)

end

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "q" => modulus k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Sel" => Fin u ↪ Fin (dimension k)
local notation "Tickets" => Bits u
local notation "smallGate" => batch (modulus k) u (count k) (width k)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

theorem compile (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k))
    (s : Ks) (e f : Sel) (h : Apart e f) (A : Mask) (v : Body) (x : Tickets) :
    Mixture smallGate (test s e f A v x (rawTest D)) ((queryPoly P).eval k) := by
  let G := fun Y ↦ save (pack s e f A v x Y)
  have hp : pull G S = pull (pack s e f A v x) (batch q N M W) := by
    unfold StoredParity.Circuit.wires stored pull G
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  obtain ⟨I,hI,p,F,ha,hb,hc,he⟩ := hd
  refine ⟨I,hI,p,fun i ↦ F i ∘ G,ha,hb,?_,fun _ ↦ he _⟩
  intro i
  have hg := (hc i).subst G
  rw [hp,show pull G {F i} = {F i ∘ G} from Set.image_singleton] at hg
  have hq : q = 2^W := by unfold modulus; rfl
  rw [IntervalCover.Circuit.Gates.Decode.query_eval]
  exact ((bundle (pack_size hq s e f h A v x)).series hg).budget (Nat.le_succ _)

end

/-! ## A short description of the effect of reordering -/

section

variable {n m u q r b k w : ℕ}
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
local notation "Tickets" => Bits u
local notation "Block" => Matrix (Fin u) (Fin m) (ZMod q)
local notation "SmallBatch" => BatchTranscript (ZMod q) u m

variable {l : ℕ}

/-- There may be a different codebook at each baseline mask A.
A representative must work for all differences T and responses y. -/
def Cover (b : ℕ) (e f : Sel) (F : Test) :=
  ∀ A : Mask, ∃ (z : Tickets → Fin b) (p : Fin b → Tickets), ∀ x (T : Block) (y : Body),
    accept F (place e f A T x,y) = accept F (place e f A T (p (z x)),y)

end

section

variable (k : ℕ) {u l : ℕ}
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "q" => modulus k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Sel" => Fin u ↪ Fin (dimension k)
local notation "Tickets" => Bits u
local notation "SmallBatch" => BatchTranscript (ZMod (modulus k)) u (count k)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)
local notation "smallFair" => ($ᵗ (BatchTranscript (ZMod (modulus k)) u (count k)))
local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
local notation "sample" => Tangent.Twin.fixed (fresh k) (count k)
variable {r b : ℕ} {δ : ℝ}

def Price (a r b : ℕ) (δ : ℝ) :=
  ∀ (z : Bits a → Fin b) (F : Fin b → BatchTranscript (ZMod q) a M → ProbComp Bool),
    (∀ i, Mixture (batch q a M W) (F i) r) →
    (𝔼 x, |score (sample x) (F (z x)) - score ($ᵗ (BatchTranscript (ZMod q) a M)) (F (z x))|) ≤ δ

theorem price (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, 0 ≤ ε i ∧ Price i (d (atRoot i)) (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨ε,hε,h⟩ := NativeScale.labeled d hd hl P J
  refine ⟨fun i ↦ max (ε i) 0,?_,?_⟩
  · simpa using hε
  filter_upwards [h] with i hi
  exact ⟨le_max_right _ _,fun z F hf ↦ (hi _ (by simp) z F hf).trans (le_max_left _ _)⟩

theorem by_mask (P : Polynomial ℕ) (hp : Price k u ((queryPoly P).eval k) b δ)
    (s : Ks) (e f : Sel) (h : Apart e f) (A : Mask) (v : Body)
    (D : offer) (hd : Mixture S D (P.eval k)) (hc : Cover b e f (rawTest D)) :
    (𝔼 x, |score (sample x) (test s e f A v x (rawTest D)) -
      score smallFair (test s e f A v x (rawTest D))|) ≤ δ := by
  obtain ⟨z,p,hz⟩ := hc A
  have ha := hp z (fun i ↦ test s e f A v (p i) (rawTest D))
    (fun i ↦ compile k P D hd s e f h A v (p i))
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) ha
  intro x _
  have he (Y : SmallBatch) : accept (test s e f A v x (rawTest D)) Y =
      accept (test s e f A v (p (z x)) (rawTest D)) Y := hz x Y.1 _
  unfold NativeParity.accept at he
  simp only [score,PartialSearch.event,he]

theorem compare (P : Polynomial ℕ) (hp : Price k u ((queryPoly P).eval k) b δ)
    (s : Ks) (e f : Sel) (h : Apart e f)
    (he : ∀ i, s (e i) = true) (hf : ∀ i, s (f i) = false)
    (v : Body) (D : offer) (hd : Mixture S D (P.eval k)) (hc : Cover b e f (rawTest D)) :
    |run (fresh k) s (0,v) (rawTest D) - score fair (rawTest D)| ≤ δ := by
  have ha := Finset.expect_le Finset.univ_nonempty (fun A _ ↦
    by_mask k P hp s e f h A v D hd hc)
  rw [Finset.expect_comm] at ha
  have hb (x : Tickets) :
      |run (fresh k) s (0,v) (rawTest D) - score fair (rawTest D)| ≤
        𝔼 A, |score (sample x) (test s e f A v x (rawTest D)) -
          score smallFair (test s e f A v x (rawTest D))| := by
    rw [← matched (fresh k) s e f h he hf v x,← independent s e f h v x,
      ← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  have hr := Finset.expect_le_expect (s := Finset.univ) (fun x _ ↦ hb x)
  rw [Finset.expect_const Finset.univ_nonempty] at hr
  exact hr.trans ha

end

end FormalProof4FHE.LWE.GSWOneCircular.RowSwap
