import FormalProof4FHE.LWE.GSWOneCircularColumnEnergySelection
import FormalProof4FHE.LWE.GSWOneCircularInsideKeySecurity

/-! # Secret bits outside the unused rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.InsideRows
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
open NativeHints (penalty)
open SpareColumns (Limited Plan Valid piece pieces report reject)
open ProjectedEvents (bill)
open Mini.Remix (atRoot smaller)
open NativeHints (record restore)
open ColumnEnergy (Witness allowance)
open NativePublic (run)
open SpareEvents (centeredAt)
open ErasedRows (Off)
open SpareColumns (Missed)
open TFHE.NoiseBounds

/-! ## Unused rows chosen with all the exterior bits -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k

local notation "Rows" => Finset (Fin (dimension k))

local notation "pool" h:arg => Option (Limited (dimension k) h)

variable {h : ℕ}

variable {d : ℕ} {J : Type}

variable {L : Type} [Fintype L]

local notation "out" T:arg => NativeHints.Label k T
local notation "rest" => NativeHints.record k
local notation "missed" => SpareColumns.miss k

theorem unchanged {T U : Rows} (hu : U ⊆ T) (l : out U) (x : ↥U → Bool) :
    rest T (InsideKey.assemble k U l x) = rest T (restore k U l) := by
  funext i
  have hi : i.val ∉ U := fun hn ↦ Finset.mem_compl.mp i.property (hu hn)
  simp [record,InsideKey.assemble,NativeHints.restore,hi]

theorem independent {T U : Rows} (hu : U ⊆ T) (f : out T → ℝ) :
    (𝔼 s, if Off k U s then f (rest T s) else 0) =
      (1/2:ℝ)^U.card * 𝔼 s, f (rest T s) := by
  rw [div_pow,one_pow,one_div,inv_mul_eq_div,eq_div_iff (by positivity),mul_comm,
    ErasedRows.condition k U (fun s ↦ f (rest T s)),InsideKey.uniform k U]
  simp only [unchanged k hu,Finset.expect_const Finset.univ_nonempty]

def Inside (T : Rows) : pool h → Prop
  | none => True
  | some U => U.val ⊆ T ∧ U.val.card = h

theorem one (T : Rows) (l : out T) (U : pool h) (hu : Inside k T U) :
    (𝔼 s, if rest T s = l then missed s U else 0) ≤
      (1/2:ℝ)^h * 𝔼 s, if rest T s = l then (1:ℝ) else 0 := by
  cases U with
  | none =>
    have hz (s : Ks) : missed s (none : pool h) = 0 := by simp [SpareColumns.miss,Missed]
    simp only [hz,ite_self,Finset.expect_const Finset.univ_nonempty]
    apply mul_nonneg (by positivity)
    exact Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num
  | some U =>
    obtain ⟨ht,he⟩ := hu
    refine le_of_eq ?_
    have hz := independent k ht (fun a ↦ if a = l then 1 else 0)
    rw [he] at hz
    refine Eq.trans ?_ hz
    apply Finset.expect_congr rfl
    intro s _
    by_cases ho : Off k U.val s <;> simp [SpareColumns.miss,Missed,ho]

end

/-! ## Charging the additional label only -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k

local notation "Rows" => Finset (Fin (dimension k))

local notation "pool" h:arg => Option (Limited (dimension k) h)

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "RowsAt" h:arg => HelperEntropy.Observation k →
  (Fin (count k) × Fin (width k)) → Option (Limited (dimension k) h)
local notation "digits" => ((count k * width k : ℕ) : ℝ)

variable {L : Type} [Fintype L]
local notation "types" => (Fintype.card L : ℝ)

local notation "out" T:arg => NativeHints.Label k T
local notation "rest" => NativeHints.record k
local notation "missed" => SpareColumns.miss k

theorem exterior (T : Rows) (u : out T → pool h) (hu : ∀ l, Inside k T (u l)) :
    (𝔼 s, missed s (u (rest T s))) ≤ (1/2:ℝ)^h := by
  have he (s : Ks) :
      missed s (u (rest T s)) = ∑ l, if rest T s = l then missed s (u l) else 0 := by simp
  simp_rw [he]
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun l _ ↦ one k T l _ (hu l)).trans_eq ?_
  rw [← Finset.mul_sum,← Finset.expect_sum_comm]
  simp

theorem choose (T : Rows) (a : Ks → L) (u : out T × L → pool h)
    (hu : ∀ l, Inside k T (u l)) :
    (𝔼 s, missed s (u (rest T s,a s))) ≤ types * (1/2:ℝ)^h := by
  refine le_trans (b := 𝔼 s, ∑ l, missed s (u (rest T s,l)))
    (Finset.expect_le_expect fun s _ ↦ Finset.single_le_sum
      (f := fun l ↦ missed s (u (rest T s,l)))
      (fun _ _ ↦ by unfold SpareColumns.miss; split <;> norm_num)
      (Finset.mem_univ (a s))) ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun l _ ↦
    exterior k T (fun e ↦ u (e,l)) (fun e ↦ hu (e,l))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]

def Local (T : Rows) (u : RowsAt h) := ∀ X p, Inside k T (u X p)

theorem many (T : Rows) (a : Ks → L) (u : out T × L → RowsAt h)
    (hu : ∀ l, Local k T (u l)) :
    (𝔼 s, bill k (u (rest T s,a s)) s) ≤ digits * (types * (1/2:ℝ)^h) := by
  unfold ProjectedEvents.bill
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro X _
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun p _ ↦
    choose k T a (fun l ↦ u l X p) (fun l ↦ hu l X p)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin]

end

end FormalProof4FHE.LWE.GSWOneCircular.InsideRows
