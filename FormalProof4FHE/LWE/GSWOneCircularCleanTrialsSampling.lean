import FormalProof4FHE.LWE.GSWOneCircularCleanTrialsComparison

/-! # Sampling without replacement and accounting for failed trials -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CleanTrials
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
open UniformCharge (eval)
open StableCharge (Valid)
open SparseClique (supports)
open ExposedGroups (clear StableAt Records)

/-! ## The probability that all sampled positions avoid the record -/

section
variable {N n : ℕ}

theorem ratio (a : ℕ) {q : ℝ} (hq : 0 ≤ q) (h : (n:ℝ) + q*N ≤ a) :
    q^n * (N.choose n:ℝ) ≤ a.choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : n ≤ a := by
      have : (n:ℝ) ≤ a := by
        have : 0 ≤ q*N := by positivity
        push_cast at h
        linarith
      exact_mod_cast this
    have h₁ : q * ↑(N-n) ≤ (↑(a-n):ℝ) := by
      have hh := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.sub_le N n) : (↑(N-n):ℝ) ≤ N) hq
      rw [Nat.cast_sub hm]
      push_cast at h
      linarith
    have h₂ := ih (by push_cast at h; linarith)
    refine le_of_mul_le_mul_right (a := (↑(n+1:ℕ):ℝ)) ?_ (by positivity)
    rw [mul_assoc,← Nat.cast_mul,← Nat.cast_mul,Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,
      Nat.cast_mul,Nat.cast_mul,pow_succ]
    calc
      _ = (q^n * ((N).choose n:ℝ)) * (q * ↑(N-n)) := by ring
      _ ≤ _ := mul_le_mul h₂ h₁ (by positivity) (by positivity)

theorem count_clear (B : Finset (Fin N)) (n : ℕ) :
    ((supports N n).filter fun A ↦ Disjoint A B) = Bᶜ.powersetCard n := by
  ext A
  simp only [Finset.mem_filter,supports,Finset.mem_powersetCard,Finset.subset_univ,true_and,
    Finset.subset_compl_iff_disjoint_left,disjoint_comm (a := B),and_comm]

end

section
variable (k : ℕ) {n : ℕ}
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))

noncomputable def probe (B : Cover) (A : ↥(supports N n)) (x : Obs) :=
  clear k A.val (B x)

theorem valid (B : Cover) : Valid (probe k (n := n) B) := by
  intro A x
  unfold probe clear
  split <;> norm_num

theorem fraction (B : Cover) (x : Obs) :
    rate (probe k (n := n) B) x = ((N-(B x).card).choose n:ℝ) / (N).choose n := by
  simp only [rate,probe]
  rw [← ActiveSet.subtype_mean (supports N n) (fun A ↦ clear k A (B x)),Finset.expect_eq_sum_div_card]
  simp only [clear,← Finset.sum_filter,count_clear,Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.card_powersetCard,Finset.card_compl,Fintype.card_fin,SparseClique.size]

theorem rate_bound (hn : n ≤ N) (B : Cover) (x : Obs)
    {p q : ℝ} (hq : 0 ≤ q) (hs : (n:ℝ) ≤ (1 - q - p)*N)
    (hb : ((B x).card:ℝ) ≤ p*N) :
    q^n ≤ rate (probe k (n := n) B) x := by
  have hm : (B x).card ≤ N := by simpa using (B x).card_le_univ
  have ht : 0 < ((N).choose n:ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [fraction,le_div_iff₀ ht]
  refine ratio _ hq ?_
  rw [Nat.cast_sub hm]
  linarith

end

/-! ## Charging each past failure to one conjunction of membership tests -/

section
variable (k : ℕ) {n : ℕ}
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Obs" => HelperEntropy.Observation k
local notation "Cover" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k

theorem quiet {D : Dets} {B : Cover} (hm : Records k D B)
    {b : ℕ} (hd : ∀ i, Mixture wire (D i) b) (T : Rows) :
    ∃ G : offer, Mixture wire G (T.card * (b + 2)) ∧
      ∀ y, eval k G y = clear k T (B y) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨_,ShiftBounds.constant k true _,fun y ↦ ?_⟩
    simp [ShiftBounds.below,clear,eval]
  | @insert p T hp ih =>
    obtain ⟨G,hG,he⟩ := ih
    refine ⟨NativeOrbit.jointly G (StablePairs.inverse k (D p)),?_,fun y ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hp,show (T.card + 1)*(b+2) = T.card*(b+2)+(b+1)+1
        by ring]
      exact NativeOrbit.jointly_size hG (NativeReserve.invert (hd p))
    have hh : eval k (NativeOrbit.jointly G (StablePairs.inverse k (D p))) y =
        eval k G y * eval k (StablePairs.inverse k (D p)) y := NativeOrbit.agree _ _ _
    rw [hh,he,StablePairs.reverse,hm]
    by_cases hn : p ∈ B y <;> by_cases ht : Disjoint T (B y) <;>
      simp [clear,Finset.disjoint_insert_left,hn,ht]

def depth (n b r : ℕ) := b + r * (n*(b+2)+2)

def Tests (n b : ℕ) (B : Cover) (r : ℕ) (f : Obs → ℝ) :=
  ∃ F : offer, Mixture wire F (depth n b r) ∧ StableAt k n B F ∧ f = eval k F

theorem extend {D : Dets} {B : Cover} (hm : Records k D B)
    {b : ℕ} (hd : ∀ i, Mixture wire (D i) b) :
    Extend (probe k (n := n) B) (Tests k n b B) := by
  rintro r f ⟨F,hf,hs,rfl⟩ A
  obtain ⟨G,hg,he⟩ := quiet k hm hd A.val
  rw [(Finset.mem_powersetCard.mp A.property).2] at hg
  let H := NativeOrbit.jointly F (StablePairs.inverse k G)
  have hh (x : Obs) : eval k H x = eval k F x * (1 - probe k B A x) := by
    have ha : eval k H x = eval k F x * eval k (StablePairs.inverse k G) x :=
      NativeOrbit.agree _ _ _
    rw [ha,StablePairs.reverse,he,probe]
  refine ⟨H,?_,?_,funext (fun x ↦ (hh x).symm)⟩
  · have hj : depth n b (r+1) = depth n b r + (n*(b+2)+1) + 1 := by unfold depth; ring
    rw [hj]
    exact NativeOrbit.jointly_size hf (NativeReserve.invert hg)
  intro T ht y x hy hu
  obtain ⟨h₁,h₂⟩ := hs T ht y x hy hu
  exact ⟨by simp only [hh,probe,h₁,h₂],h₂⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.CleanTrials
