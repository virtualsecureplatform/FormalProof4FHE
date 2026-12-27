import FormalProof4FHE.LWE.GSWOneCircularRowChoicesSelection

/-! # Security with a small choice of pivotal rows -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowChoices
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open Pivotal (mass Active initial earlier origin budget)

/-! ## Negligible cost for a logarithm times an iterated logarithm of rows -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

local notation "T" => (@Finset.univ (Fin (dimension k)) _)

local notation "M" => count k

local notation "high" => NativeHints.upperPart k Finset.univ
local notation "Order" => Equiv.Perm (Fin (count k))
local notation "D₀" => dimension (atRoot k)

local notation "Rows" => Finset (Fin (dimension k))

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem finite (D : offer) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k D₀ D ε) (h : Allows k D σ)
    (hn : Pivotal.cost k ≤ N) :
    internalGap k T D ≤ M * charge k ε := by
  have ha : ∀ a ≤ M, |mass k σ D (origin k) a - mass k σ D (origin k) 0| ≤
      (a:ℝ) * charge k ε := by
    intro a hu
    induction a with
    | zero => simp
    | succ a ih =>
      refine (abs_sub_le _ (mass k σ D (origin k) a) _).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((a:ℝ)*_)]
      have ht := increment k D (origin k) σ hc h hn ⟨a,hu⟩
      exact add_le_add ht (ih (Nat.le_of_succ_le hu))
  have he := ha M le_rfl
  have h0 (s : Ks) : observeBody k D s (body k T s) = price k D (origin k) 0 s := by
    simpa only [Pi.zero_apply,add_zero] using Pivotal.fixed k D s 0
  rw [Pivotal.mass,Pivotal.mass,Pivotal.first,Pivotal.last] at he
  simp only [internalGap,Finset.expect_sub_distrib,h0,Pivotal.fixed k D _ (high)]
  exact he

theorem negligible_charge {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal ((count i:ℝ) * charge i (ε i))) := by
  have ht := negligible_ofReal_add (scaled rowPolynomial log_decay)
    (scaled size (Pivotal.loss_small he))
  refine negligible_of_le ?_ ht
  intro i
  rw [charge,number,rowPolynomial_eval,size_eq,Pivotal.loss]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

theorem fit : ∀ᶠ i in atTop, number i ≤ dimension i := by
  filter_upwards [eventually_ge_atTop 1] with i hi
  have h : Nat.log 2 (logWidth i) ≤ logWidth i := Nat.log_le_self _ _
  rw [number,reach]
  calc
    _ ≤ (i+1)*(i+1) := Nat.mul_le_mul (log_fit i) (h.trans (log_fit i))
    _ ≤ dimension i := by
      rw [← sq,Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
      refine (Nat.pow_le_pow_right (by omega : 0 < i+1) (by decide : 2 ≤ 5)).trans ?_
      exact Nat.le_mul_of_pos_left _ (by decide)

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ σ, Allows i (D i) σ) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  have ht : ∀ᶠ i in atTop, NativeHints.reserve i ≤
      (Finset.univ : Finset (Fin (dimension i))).card :=
    RelativeMask.all.mono fun i hi ↦ RelativeMask.reserve_le i _ hi
  rw [NativeHints.iff_internal hl P D hD (fun _ ↦ Finset.univ) ht]
  obtain ⟨ε,he,ha⟩ := BinaryAux.transfer dimension (fun _ ↦ le_rfl) hl P
  refine negligible_of_eventuallyLE ?_ (negligible_charge he)
  filter_upwards [ha,h,Pivotal.full_rate 1] with i hi hb hc
  obtain ⟨σ,hs⟩ := hb
  rw [one_mul] at hc
  exact ENNReal.ofReal_le_ofReal (finite i (D i) σ (hi _ (hD i)) hs hc)

end

/-! ## A different set of permitted rows at every comparison -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k

local notation "W" => width k
local notation "Sq" => Bits (dimension k) → Bits (dimension k) → ℝ

local notation "Order" => Equiv.Perm (Fin (count k))

local notation "Rows" => Finset (Fin (dimension k))

def Local (D : offer) (σ : Order) (R : (Sq) → Prop) :=
  ∀ c i j b, Active k c i j b → ∃ P : Rows, number k ≤ P.card ∧
    ∀ p ∈ P, ∀ l, b.val ≤ l → l < W → ∀ X, R (Pivotal.table k D σ p c l X)

def Ranked (D : offer) (σ : Order) :=
  Local k D σ (fun f ↦ (Matrix.of f).rank ≤ Pivotal.budget k)

def Interactive (D : offer) (σ : Order) :=
  Local k D σ (NativeSparse.Random 1 (N-Pivotal.cost k))

theorem rank (D : offer) (σ : Order) (h : Ranked k D σ) : Allows k D σ := by
  intro c i j b hc
  obtain ⟨P,hp,ht⟩ := h c i j b hc
  exact ⟨P,hp,fun p hu l hl hw ↦ RowColumn.via_rank k D c l _ (ht p hu l hl hw)⟩

theorem random (D : offer) (σ : Order) (h : Interactive k D σ) : Allows k D σ := by
  intro c i j b hc
  obtain ⟨P,hp,ht⟩ := h c i j b hc
  refine ⟨P,hp,fun p hu l hl hw X ↦ ?_⟩
  rw [Pivotal.budget,Nat.cast_pow,Nat.cast_ofNat]
  exact NativeDiagonal.random_energy (ht p hu l hl hw X)

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem by_rank (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ σ, Ranked i (D i) σ) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine original hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨σ,hσ⟩ := hi
  exact ⟨σ,rank i _ σ hσ⟩

theorem interactive (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ σ, Interactive i (D i) σ) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine original hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨σ,hσ⟩ := hi
  exact ⟨σ,random i _ σ hσ⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.RowChoices
