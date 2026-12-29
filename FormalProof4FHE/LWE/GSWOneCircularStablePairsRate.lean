import FormalProof4FHE.LWE.GSWOneCircularStableRecordsSecurity

/-! # Stable pair tests and the probability of hitting their records -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StablePairs
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open UniformCharge (eval shift)
open StableCharge (Stable)
open PairPacking (Meets)
open PairMarkers (Marks hits)

/-! ## Testing whether a block contains any marked pair -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Obs" => HelperEntropy.Observation k
local notation "sets" => PositiveSet.sets k
local notation "Names" => Finset (Fin (dimension k) × Fin (dimension k))
local notation "readers" => (Fin (dimension k) × Fin (dimension k) → ViewObserver k)
local notation "ListAt" => HelperEntropy.Observation k → Finset (Fin (dimension k) × Fin (dimension k))
local notation "M₂" => amount k * (amount k - 1)

def inverse (D : offer) : offer := fun x ↦ (! ·) <$> D x

theorem reverse (D : offer) (y : Obs) : eval k (inverse k D) y = 1 - eval k D y := by
  unfold eval inverse
  rw [probOutput_not_map,Bool.not_true,IntervalCover.Circuit.Gates.Decode.complement]
  rfl

def Clear (T U : Names) := ∀ p ∈ T, p ∉ U

noncomputable def flag (U : Names) (A : ↥sets) : ℝ :=
  if Clear k (hits k A) U then 0 else 1

theorem quiet {S : ListAt} {D : readers} (hm : Marks k D S)
    {b : ℕ} (hd : ∀ p, Mixture wire (D p) b) (T : Names) :
    ∃ G : offer, Mixture wire G (T.card * (b + 2)) ∧
      ∀ y, eval k G y = if Clear k T (S y) then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨_,ShiftBounds.constant k true _,fun y ↦ ?_⟩
    simp [ShiftBounds.below,Clear,eval]
  | @insert p T hp ih =>
    obtain ⟨G,hG,he⟩ := ih
    refine ⟨NativeOrbit.jointly G (inverse k (D p)),?_,fun y ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hp,show (T.card + 1)*(b+2) = T.card*(b+2)+(b+1)+1
        by ring]
      exact NativeOrbit.jointly_size hG (NativeReserve.invert (hd p))
    have hh : eval k (NativeOrbit.jointly G (inverse k (D p))) y =
        eval k G y * eval k (inverse k (D p)) y := NativeOrbit.agree _ _ _
    rw [hh,he,reverse,hm]
    have hu : Clear k (insert p T) (S y) ↔ p ∉ S y ∧ Clear k T (S y) := by simp [Clear]
    by_cases hn : p ∈ S y <;> by_cases ht : Clear k T (S y) <;> simp [hu,hn,ht]

theorem test {S : ListAt} {D : readers} (hm : Marks k D S)
    {b : ℕ} (hd : ∀ p, Mixture wire (D p) b) (A : ↥sets) :
    ∃ B : offer, Mixture wire B (M₂*(b+2)+1) ∧
      ∀ y, eval k B y = flag k (S y) A := by
  obtain ⟨G,hG,he⟩ := quiet k hm hd (hits k A)
  rw [PairMarkers.hits_card] at hG
  refine ⟨inverse k G,NativeReserve.invert hG,fun y ↦ ?_⟩
  rw [reverse,he,flag]
  split <;> norm_num

end

/-! ## Agreement of stable pair records across one hidden shift -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "sets" => PositiveSet.sets k
local notation "probes" V:arg => (fun i ↦ UniformCharge.eval k (V i))
local notation "Pair" => Fin (dimension k) × Fin (dimension k)
local notation "Names" => Finset (Fin (dimension k) × Fin (dimension k))
local notation "readers" => (Fin (dimension k) × Fin (dimension k) → ViewObserver k)
local notation "ListAt" => HelperEntropy.Observation k → Finset (Fin (dimension k) × Fin (dimension k))
local notation "M₂" => amount k * (amount k - 1)

def Preserves (S : ListAt) (F : offer) :=
  ∀ y x, (PairMarkers.stored k).free x = (PairMarkers.stored k).free y →
    (∀ p ∈ S y, (PairMarkers.stored k).pair x p = (PairMarkers.stored k).pair y p) →
      eval k F x = eval k F y ∧ S x = S y

theorem clean {A : ↥sets} {U : Names} :
    Clear k (hits k A) U ↔ ∀ p ∈ U, ¬Meets A.val p := by
  simp only [Clear,hits,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h p hp hm ↦ h p hm hp,fun h p hm hp ↦ h p hp hm⟩

theorem unchanged {x y : Obs} {A : ↥sets} {S : ListAt} {F : offer}
    (hs : Preserves k S F) (he : x = y + shift k A)
    (ha : Clear k (hits k A) (S x) ∨ Clear k (hits k A) (S y)) :
    eval k F x = eval k F y ∧ S x = S y := by
  have ht : x + (-shift k) A = y := by rw [he,Pi.neg_apply,add_neg_cancel_right]
  have he' : (PairMarkers.stored k).free y = (PairMarkers.stored k).free x := by
    rw [← ht]
    exact (PairMarkers.stored k).fixed _ _
  have hp (p : Pair) (hn : ¬Meets A.val p) :
      (PairMarkers.stored k).pair y p = (PairMarkers.stored k).pair x p := by
    rw [← ht]
    exact (PairMarkers.stored k).outside _ _ _ hn
  rcases ha with h|h
  · obtain ⟨h₁,h₂⟩ := hs x y he' fun p hq ↦ hp p ((clean k).mp h p hq)
    exact ⟨h₁.symm,h₂.symm⟩
  exact hs y x he'.symm fun p hq ↦ (hp p ((clean k).mp h p hq)).symm

theorem stable {S : ListAt} {F : offer} (hs : Preserves k S F)
    {B : ↥sets → offer} (hb : ∀ A y, eval k (B A) y = flag k (S y) A) :
    Stable (shift k) (probes B) (eval k F) := by
  intro A y
  by_cases ha : Clear k (hits k A) (S (y + shift k A)) ∨ Clear k (hits k A) (S y)
  · obtain ⟨he,hc⟩ := unchanged k hs rfl ha
    exact Or.inr ⟨he,fun j ↦ by simp only [hb,hc]⟩
  push Not at ha
  exact Or.inl (by simp [hb,flag,ha])

noncomputable def chance (U : Names) : ℝ := 𝔼 A, flag k U A

theorem pair [Nonempty sets] {S : ListAt} {D : readers} (hm : Marks k D S) (y : Obs) :
    (N:ℝ) * ↑(N-1 : ℕ) * chance k (S y) ≤ (↑(M₂:ℕ):ℝ) * (S y).card := by
  have he : PairMarkers.total k D y ≤ ((S y).card:ℝ) := by
    calc
      _ ≤ ∑ p, if p ∈ S y then (1:ℝ) else 0 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [hm]
        split_ifs <;> norm_num
      _ = _ := by rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
          Finset.sum_const,nsmul_eq_mul,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← PairMarkers.average]
  refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun A _ ↦ ?_) (by positivity)
  rw [PairMarkers.sum]
  have hn (p : Pair) (h : p ∈ Finset.univ) :
      0 ≤ PairMarkers.ticket k A p * eval k (D p) y := by
    rw [hm,PairMarkers.ticket]
    split_ifs <;> norm_num
  rw [flag]
  split
  · exact Finset.sum_nonneg hn
  next h =>
    rw [clean] at h
    push Not at h
    obtain ⟨p,hp,hm'⟩ := h
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ p))
    rw [hm,PairMarkers.ticket,ite_eq_left hp,ite_eq_left hm',one_mul]

theorem vertex (hm : m ≤ N) (i : I) :
    (𝔼 A : ↥sets, if i ∈ A.val then (1:ℝ) else 0) = (m:ℝ) / N := by
  have h := Interaction.monomial_mean {i} m hm
  rw [PackingDegree.law,ActiveSet.subtype_mean,Finset.card_singleton,
    Nat.choose_one_right,Nat.choose_one_right] at h
  simp only [Interaction.layer,Interaction.monomialAt,Finset.singleton_subset_iff] at h
  exact h

theorem cover (hm : m ≤ N) (U : Names) (B : Rows)
    (hu : ∀ p ∈ U, p.1 ≠ p.2 → p.1 ∈ B ∨ p.2 ∈ B) :
    chance k U ≤ (B.card:ℝ) * ((m:ℝ)/N) := by
  calc
    _ ≤ 𝔼 A : ↥sets, ∑ i ∈ B, if i ∈ A.val then (1:ℝ) else 0 := by
      refine Finset.expect_le_expect fun A _ ↦ ?_
      have hn (i : I) (_ : i ∈ B) : (0:ℝ) ≤ if i ∈ A.val then 1 else 0 := by
        split <;> norm_num
      rw [flag]
      split
      · exact Finset.sum_nonneg hn
      next h =>
        rw [clean] at h
        push Not at h
        obtain ⟨p,hp,hx,hy,he⟩ := h
        rcases hu p hp he with hl|hl
        · exact le_trans (by rw [ite_eq_left hx]) (Finset.single_le_sum hn hl)
        exact le_trans (by rw [ite_eq_left hy]) (Finset.single_le_sum hn hl)
    _ = _ := by
      rw [Finset.expect_sum_comm]
      simp only [vertex k hm,Finset.sum_const,nsmul_eq_mul]

end

end FormalProof4FHE.LWE.GSWOneCircular.StablePairs
