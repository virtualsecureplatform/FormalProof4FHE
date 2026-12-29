import FormalProof4FHE.LWE.GSWOneCircularStoredBoxSecurity

/-! # A signed set with side information on the same binary secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseSigns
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
open Tangent.Clique.Direct.Flip.Original (size)
open FreeSet (aux rounds)
open PrecisionBudget (span)
open NativeTriangle (budget)

open SparseClique (few encode shift)
open FreshSphere (flip)
open FreeSet (amount)
open LabeledProjection (Simulates)
open OuterLWE (value)
open IntervalDepth (observe)
open NativeParity (offset offset_run)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product)

/-! ## Overlap labels and the minority positions of a signed set -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "q" => modulus k
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)

/-- The support family pays for the minority positions, a freely selected
label and all overlap counts of the projected binary secret. -/
def Room (T : Finset Rows) (h l : ℕ) :=
  (∀ A ∈ T, A.card = 2*h) ∧
    ((few N h).card * l * (2*(2*h)+1)^d) * 2^(2*w) ≤ T.card

theorem energy {T : Finset Rows} [Nonempty T] {J : Type} [Fintype J] {h : ℕ}
    (ht : Room k T h (Fintype.card J)) (t : Ks) (tag : T → ↥(few N h) × J) :
    ProjectionTest.Energy k (fun A : T ↦ flip t A.val) tag d β := by
  intro C f hf
  obtain ⟨a,v,hv⟩ := FreeSet.label t C ht.1
  simp only [hv]
  refine LocalReserve.selection w (fun x ↦ (tag x,a x))
    (fun i x ↦ f i.1 (v i.2) (flip t x.val))
    (fun _ ↦ LocalReserve.unit _ (hf _ _) _ (FreeSet.injective t)) ?_
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using ht.2

def place {h : ℕ} (t : Ks) (B : ↥(few N h)) (z : Y) :=
  SparseClique.translate k (SparseClique.center q (t,B)) z

theorem phase (h : ℕ) (s a₀ : Ks) (A : Rows) (ha : A.card = 2*h) (z : Y) :
    offset s (place k (flip s A) (encode h s a₀ A).2 z) =
      sig s - shift k a₀ A + z := by
  change offset s (SparseClique.translate k (SparseClique.center q (encode h s a₀ A)) z) = _
  rw [SparseClique.shift,← signal_product,← SparseClique.same k h s a₀ A ha,← mulVec_sub,
    SparseClique.linearize,mulVec_sub]
  simp only [SparseClique.translate,offset,vecMul_neg,vecMul_transpose,mulVec_mulVec]
  abel

theorem realize (h : ℕ) (D : offer) (s a₀ : Ks) (A : Rows) (ha : A.card = 2*h) (z : Y) :
    value k µ D s (place k (flip s A) (encode h s a₀ A).2 z) =
      observe k µ D s (sig s - shift k a₀ A + z) := by
  rw [OuterLWE.value,offset_run,phase k h s a₀ A ha]
  rfl

end

/-! ## Revealing the flipped secret with an arbitrary extra label -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "Sgn" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "fee" => IntervalFifteen.price k

variable {T : Finset (Finset (Fin (dimension k)))} [Nonempty T] {J : Type} [Fintype J]
  {h : ℕ} {ε : ℝ}

noncomputable def gap (s a₀ : Ks) (A : Rows) (z : Y) (D : offer) :=
  |observe k µ D s (sig s - shift k a₀ A + z) - score fair D|

theorem point (ht : Room k T h (Fintype.card J)) (t : Ks)
    (signs : T → Ks) (tag : T → J) (z : J → Y) (F : J → offer)
    (hc : ∀ j, Simulates k (F j) ε) :
    (𝔼 A : T, gap k (flip t A.val) (signs A) A.val (z (tag A)) (F (tag A))) ≤ fee ε := by
  let code (A : T) := ((encode h (flip t A.val) (signs A) A.val).2,tag A)
  have H := LabeledProjection.translated_bound k _ _ (energy k ht t code)
    (fun p ↦ F p.2) (fun p ↦ hc p.2) (fun p ↦ place k t p.1 (z p.2))
  refine le_trans (le_of_eq ?_) H
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  have hr := realize k h (F (tag A)) (flip t A.val) (signs A) A.val
    (ht.1 _ A.property) (z (tag A))
  rw [show flip (flip t A.val) A.val = t from (FreeSet.move A.val).symm_apply_apply t] at hr
  simp only [gap,code,hr]

theorem average (ht : Room k T h (Fintype.card J))
    (signs : Sgn) (tag : Ks → Rows → J) (z : Ks → J → Y) (F : Ks → J → offer)
    (hc : ∀ t j, Simulates k (F t j) ε) :
    (𝔼 A : T, 𝔼 s, gap k s (signs s A.val) A.val (z (flip s A.val) (tag s A.val))
      (F (flip s A.val) (tag s A.val))) ≤ fee ε := by
  have hx (t : Ks) := point k ht t (fun A ↦ signs (flip t A.val) A.val)
    (fun A ↦ tag (flip t A.val) A.val) (z t) (F t) (hc t)
  have hu := Finset.expect_le (s := Finset.univ) Finset.univ_nonempty
    (fun t _ ↦ hx t)
  rw [Finset.expect_comm] at hu
  refine le_trans (le_of_eq ?_) hu
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  symm
  refine Fintype.expect_equiv (FreeSet.move A.val) _ _ fun t ↦ ?_
  have he : flip (FreeSet.move A.val t) A.val = t := (FreeSet.move A.val).symm_apply_apply t
  rw [he]
  rfl

end

/-! ## Room for additional observations at the small support size -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "m" => amount k

def half := 64*(rounds k)^3

theorem twice : 2*half k = m := by unfold half FreeSet.amount; ring

theorem charge {h n b : ℕ} (hn : 2*h ≤ n)
    (hc : 2^(3*h) * b ≤ (n-h).choose h) :
    (few n h).card * b ≤ n.choose (2*h) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : h ≤ 2*h))
  rw [Nat.choose_mul (by omega : h ≤ 2*h),show 2*h-h = h by omega]
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (SparseClique.few_le h (by omega)))
    (Nat.choose_le_two_pow _ _)) ?_
  rw [mul_assoc,mul_assoc,mul_comm b,← mul_assoc (2^h),← pow_add,show h+2*h = 3*h by omega]
  exact Nat.mul_le_mul_left _ hc

theorem space {h : ℕ} (ht : 8*h ≤ K) :
    2*h ≤ N ∧ 2^(3*h) * (K^(2*h)*K^(2*h)) ≤ (N-h).choose h := by
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  have hs : h * (2^3 * K^4) ≤ K^5 := by
    rw [← mul_assoc,pow_succ K 4,mul_comm (K^4)]
    exact Nat.mul_le_mul_right _ (by norm_num; omega)
  have hp : K ≤ K^5 := Nat.le_self_pow (by decide) _
  refine ⟨by omega,?_⟩
  rw [← pow_add,show 2*h+2*h = 4*h by omega,pow_mul 2,pow_mul K,← mul_pow]
  exact FreshSphere.choose_lower (by omega)

theorem budget (hk : FreeSet.Ready k) (hs : 4*m ≤ span k)
    {l : ℕ} (hl : l ≤ K^m) :
    Room k (PositiveSet.sets k) (half k) l := by
  have hm : 8 * half k ≤ K := by
    have := twice k
    have hu : span k ≤ K := (Nat.log_lt_self 2 (Nat.succ_ne_zero k)).le
    omega
  obtain ⟨hn,hc⟩ := space k hm
  have hu := charge hn hc
  rw [twice] at hu
  refine ⟨fun A hA ↦ (Finset.mem_powersetCard.mp hA).2.trans (twice k).symm,?_⟩
  rw [twice,PositiveSet.sets,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,
    mul_assoc,mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hl (FreeSet.capacity k hk.2.1))).trans hu

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseSigns
