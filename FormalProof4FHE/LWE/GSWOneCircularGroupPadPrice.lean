import FormalProof4FHE.LWE.GSWOneCircularGroupPadPlan

/-! # Conditional security at all leaves of the partition -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupPad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size_eq)
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)
open FreeSet (aux)
open NativeTriangle (budget)

open Tangent.Clique.Direct

open StoredPad (pad)

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeSpread (SmallCost)
open ReindexedBlock (shrink)
open IntervalCover.Circuit.Gates
open StoredParity.Circuit.Correction.Worst.Padding

/-! ## Mean conditional error after adaptive disclosures -/

section
variable (k j : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "q" => modulus k
local notation "W" => width k
local notation "μ" => noise k
local notation "test" n:arg => BatchTranscript (ZMod (modulus k)) n (count k) → ProbComp Bool
local notation "fair" n:arg => ($ᵗ (BatchTranscript (ZMod (modulus k)) n (count k)))
local notation "d" => aux j
local notation "charge" => Polynomial.eval k (queryPoly 0)
local notation "price" P:arg δ:arg => SmallCost (modulus (FreeSet.index j)) (aux j)
  (count j) (width (FreeSet.index j)) (Polynomial.eval k (NativeResize.overhead P))
  (narrow (FreeSet.index j)) δ

noncomputable def gap {n : ℕ} (F : test n) (s : Bits n) :=
  |score (Tangent.Twin.fixed μ M s) F - score (fair n) F|

theorem leaf (hj : j ≤ k) (P : Polynomial ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hc : price P δ)
    {l : ℕ} {α : Type} (z : Bits d → α) (he : (Finset.univ.image z).card ≤ l)
    (F : α → test d) (hg : ∀ s, Mixture (batch q d M W) (F (z s)) (P.eval k)) :
    (𝔼 s, gap k (F (z s)) s) ≤ ReindexedBlock.loss k j + l * δ := by
  let S := Finset.univ.image z
  let v (s : Bits d) : S := ⟨z s,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩⟩
  refine ReindexedBlock.selected k j hj P hδ hc (show Fintype.card S ≤ l by
    rw [Fintype.card_coe]; exact he) v (fun i ↦ F i.val) ?_
  rintro ⟨a,ha⟩
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ha
  exact hg s

theorem cost {u v : ℕ} (hv : 0 < v) (hn : u+v ≤ N) (a : ℕ) :
    u * charge + ((u+v+1)*M*W*adder W+a) ≤ (u+v)*charge + a := by
  rw [← add_assoc,add_mul u v]
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ hv)
  rw [query_eval,Polynomial.eval_zero,Decode.queryCost,add_zero]
  exact le_trans (by gcongr : (u+v+1)*M*W*adder W ≤ (N+1)*M*W*adder W) (Nat.le_succ _)

theorem adaptive (hj : j ≤ k) (P : Polynomial ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hc : price P δ)
    {n l : ℕ} {α : Type} {z : Bits n → α} (h : Plan d l z) (hn : n ≤ N)
    (F : α → test n) {a : ℕ} (hg : ∀ s, Mixture (batch q n M W) (F (z s)) a)
    (ha : n * charge + a ≤ P.eval k) :
    (𝔼 s, gap k (F (z s)) s) ≤ ReindexedBlock.loss k j + l * δ := by
  induction h generalizing a with
  | leaf he =>
    apply leaf k j hj P hδ hc _ he F
    intro s
    obtain ⟨I,hI,p,f,hp,ht,hf,hs⟩ := hg s
    exact ⟨I,hI,p,f,hp,ht,fun i ↦ (hf i).budget ((Nat.le_add_left _ _).trans ha),hs⟩
  | @ask u v z e f hv hf h ih =>
    rw [average e f]
    refine Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_
    obtain ⟨A,b,hb⟩ := GroupedLWE.affine («q» := q) (toggle hf y)
    let G := fun i ↦ GroupedLWE.reader e A b (F i)
    have ht := ih y ((Nat.le_add_right _ _).trans hn) G
      (fun s ↦ GroupedLWE.gate e (show q = 2^W by unfold modulus; rfl) A b
        (hg (insert e f y s))) ((cost k hv hn _).trans ha)
    refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) ht
    intro s _
    unfold gap
    exact congrArg abs (congrArg₂ (· - ·) (GroupedLWE.real μ e A b _ _ (hb s) _)
      (GroupedLWE.reference e A b _))

end

/-! ## The stored game with the plaintext and selected pad relations visible -/

section
variable (k : ℕ)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Ks" => Bits (dimension k)
local notation "Joint" => Finset (Fin (dimension k)) → ViewObserver k
local notation "price" P:arg δ:arg j:arg => SmallCost (modulus (FreeSet.index j)) (aux j)
  (count j) (width (FreeSet.index j)) (Polynomial.eval k (NativeResize.overhead P))
  (narrow (FreeSet.index j)) δ
local notation "rate" j:arg l:arg δ:arg => ReindexedBlock.loss k j + (l:ℝ) * δ

noncomputable def budget (P : Polynomial ℕ) := Flip.Original.size * queryPoly 0 + queryPoly P

theorem stored (j : ℕ) (hj : j ≤ k) (P : Polynomial ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hc : price (budget P) δ j)
    {l : ℕ} {α : Type} {z : Ks → α} (h : Plan (aux j) l z)
    (F : α → offer) (x : α → Ks) (hg : ∀ s, Mixture wire (F (z s)) (P.eval k)) :
    (𝔼 s, StoredPad.error k (F (z s)) s (x (z s))) ≤ rate j l δ := by
  let G := fun a ↦ NativeResize.query k (F a) (stamp g pub (x a))
  have h' := adaptive k j hj (budget P) hδ hc h le_rfl G
    (fun s ↦ NativeResize.query_gate k _ P (hg s) _) (by
      rw [budget,Polynomial.eval_add,Polynomial.eval_mul,size_eq])
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) h'
  intro s _
  unfold StoredPad.error gap
  rw [show score fair (F (z s)) =
      score ($ᵗ HelperEntropy.Observation k) (G (z s)) from
    (NativeResize.query_fair k _ _).symm]
  rfl

/-- With the plaintext fixed, the pad selects a reader by adaptive queries. -/
def Allowed (u l : ℕ) (x : Ks) (D : Joint) :=
  Plan u l (fun s ↦ D (pad k s x))

theorem known (j : ℕ) (hj : j ≤ k) (P : Polynomial ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hc : price (budget P) δ j)
    {l : ℕ} (x : Ks) (D : Joint) (h : Allowed k (aux j) l x D) (hg : StoredPad.Fits k D (P.eval k)) :
    |PadDisclosure.exposed k x D - StoredPad.uniform k D| ≤ rate j l δ := by
  rw [PadDisclosure.exposed,StoredPad.uniform,← PadDisclosure.mean k x,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (stored k j hj P hδ hc h id (fun _ ↦ x) (fun s ↦ hg _))

theorem fresh (j : ℕ) (hj : j ≤ k) (P : Polynomial ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hc : price (budget P) δ j)
    {l : ℕ} (x : Ks) (D : Joint) (h : Allowed k (aux j) l x D) (hg : StoredPad.Fits k D (P.eval k)) :
    |PadDisclosure.hidden k x D - StoredPad.uniform k D| ≤ rate j l δ := by
  rw [PadDisclosure.hidden,StoredPad.uniform,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_)
  conv_lhs => rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score fair (D T))]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (stored k j hj P hδ hc h (fun _ ↦ D T) (fun _ ↦ x) (fun s ↦ hg T))

theorem finite (j : ℕ) (hj : j ≤ k) (P : Polynomial ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hc : price (budget P) δ j)
    {l : ℕ} (D : Ks → Joint) (h : ∀ x, Allowed k (aux j) l x (D x))
    (hg : ∀ x, StoredPad.Fits k (D x) (P.eval k)) :
    PadDisclosure.revealed k D ≤ (rate j l δ) + (rate j l δ) := by
  rw [PadDisclosure.revealed,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  exact (abs_sub_le _ (StoredPad.uniform k (D x)) _).trans (add_le_add
    (known k j hj P hδ hc x _ (h x) (hg x)) ((abs_sub_comm _ _).le.trans
      (fresh k j hj P hδ hc x _ (h x) (hg x))))

end

/-! ## Uniform control over adaptive choices of message and circuit -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

def Reads (k p l : ℕ) {α : Type} (z : Bits (dimension k) → α) :=
  ∃ u, aux k ≤ (p+1)*u ∧ Plan u l z

def Uniform (k p l a : ℕ) (ε : ℝ) :=
  ∀ {α : Type} {z : Bits (dimension k) → α}, Reads k p l z →
   ∀ (F : α → ViewObserver k) (x : α → Bits (dimension k)),
    (∀ s, Mixture (StoredParity.Circuit.wires k) (F (z s)) a) →
    (𝔼 s, StoredPad.error k (F (z s)) s (x (z s))) ≤ ε

def Disclosed (k p l a : ℕ) (ε : ℝ) :=
  ∀ D : Bits (dimension k) → Finset (Fin (dimension k)) → ViewObserver k,
    (∀ x, Reads k p l (fun s ↦ D x (pad k s x))) →
    (∀ x, StoredPad.Fits k (D x) a) →
    PadDisclosure.revealed k D ≤ ε + ε

theorem smaller {k p l : ℕ} {α : Type} {z : Bits (dimension k) → α}
    (hs : (p+1)*aux (shrink p k) ≤ aux k) (h : Reads k p l z) :
    Plan (aux (shrink p k)) l z := by
  obtain ⟨u,hu,hp⟩ := h
  exact thin (le_of_mul_le_mul_left (hs.trans hu) (by positivity)) hp

theorem uniform (hl : regular) (p : ℕ) (P L : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Uniform i p (L.eval i) (P.eval i) (ε i) ∧
        Disclosed i p (L.eval i) (P.eval i) (ε i) := by
  have h := ReindexedBlock.scale p
  let a := 3*(4*(p+1))
  let B := NativeResize.overhead (budget P)
  obtain ⟨δ,hδ,he,hc⟩ := OuterLWE.uniform_cost _ _ hl (B.comp (Polynomial.X^a))
  let ε := fun i ↦ ReindexedBlock.loss i (shrink p i) + L.eval i * δ (shrink p i)
  refine ⟨ε,negligible_ofReal_add (ReindexedBlock.small h)
    (scaled L (ReindexedBlock.preserve h he)),?_⟩
  filter_upwards [h,ReindexedBlock.factor p] with i hi hs
  have ht : B.eval i ≤ (B.comp (Polynomial.X^a)).eval (shrink p i) := by
    rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
    exact Mini.Remix.poly_mono _ hi.2
  constructor
  · intro α z hz F x hg
    exact stored i _ hi.1 P (hδ _) (fun g h' ↦ hc _ _ (h'.budget ht)) (smaller hs hz) F x hg
  intro D hd hg
  exact finite i _ hi.1 P (hδ _) (fun g h' ↦ hc _ _ (h'.budget ht)) D
    (fun x ↦ smaller hs (hd x)) hg

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupPad
