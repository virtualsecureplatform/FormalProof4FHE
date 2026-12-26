import FormalProof4FHE.LWE.GSWOneCircularWordFlagsSecurity

/-! # Charging adaptive reads to exceptional pairs -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseReads
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot)
open PrecisionTrace (Follows marks Total)
open PrecisionGates (Positions heavy twoWidths twoWidths_fits at_root)
open PrecisionBudget (span quota)
open SparseSelect (Restores allowance)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (grows)
open DigitSchedule (Cheap)
open DigitSlice (Observers Secure)
open Finset

/-! ## Total read cost and the expected number of flagged pairs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Graph" => Finset (Triangle.Index (dimension k))
local notation "κ" => k+1
local notation "L" => (span k + 1)
local notation "B" => PrecisionBudget.limit k

open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

theorem capacity (hk : 1 ≤ k) : L * κ^15 ≤ 8 * Nat.choose N 2 * B := by
  have hm : κ^5 ≤ 8*quota k := PrecisionGates.division _ 4 (by decide)
    ((show 4 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left (by omega) _))
  have hc : (κ^5)^2 ≤ Nat.choose N 2 := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have hu : 0 < κ^5 := by positivity
    have hn : N = 2*κ^5 := size_eq k
    calc
      _ = N*κ^5 := by rw [hn]; ring
      _ ≤ N*(N-1) := Nat.mul_le_mul_left _ (by omega)
  calc
    _ = L * ((κ^5)^2 * κ^5) := by ring
    _ ≤ L * (Nat.choose N 2 * (8*quota k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hm)
    _ = _ := by unfold PrecisionBudget.limit; ring

theorem few (hk : 1 ≤ k) {D t r : ℕ} (G : Graph) (hg : G.card * B ≤ r)
    (hr : 8*r*D^2 ≤ (t+1)*L*κ^15) :
    SparseCover.Few D t G := by
  have hu : 2 * D.choose 2 ≤ D^2 := by
    rw [Nat.choose_two_right,sq]
    exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left D (Nat.sub_le D 1))
  apply le_of_mul_le_mul_right _ (show 0 < 8*B from Nat.mul_pos (by decide)
    (PrecisionTrace.positive k hk))
  calc
    _ = 8*(G.card * B)*(2*D.choose 2) := by ring
    _ ≤ 8*r*D^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hg) hu
    _ ≤ (t+1)*(L*κ^15) := by rwa [← mul_assoc]
    _ ≤ (t+1)*(8 * Nat.choose N 2 * B) := Nat.mul_le_mul_left _ (capacity k hk)
    _ = _ := by ring

end

/-! ## Applying one counting bound to bit records and word queries -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Flags" => StoredParity.Circuit.View k → Finset (Triangle.Index (dimension k))
local notation "Fn" => StoredParity.Circuit.View k → Bool
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "S" => StoredParity.Circuit.wires k
local notation "κ" => k+1
local notation "L" => (span k + 1)
local notation "B" => PrecisionBudget.limit k

theorem restore (hk : 48 ≤ k)
    {f : StoredParity.Circuit.View k → Bool}
    {V : StoredParity.Circuit.View k → Positions (dimension k) (width k)}
    (hf : Follows k f V) : Restores k (marks k V) f (PrecisionBudget.charge k) := by
  intro A z ha
  refine PrecisionTrace.internal k hk A (V := V) ?_ ha
  intro c u r hc X Y hx hy ht hr
  obtain ⟨hx',he⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨hh,hv⟩ := hf c u r hc X Y hx' hy ht hr
  have hm : marks k V (save X) = marks k V (save Y) := congrArg (fun T ↦ heavy T B) hv
  exact ⟨Bool.and_eq_true_iff.mpr ⟨hh,hm ▸ he⟩,hv⟩

theorem words (hk : 2^18 ≤ κ) : B ≤ WordBudget.budget k := by
  have h1 : 18 ≤ WordBudget.digits k := Nat.le_log_of_pow_le (by decide) hk
  have h2 := WordBudget.slack_le k
  have h3 : L ≤ 4*(WordBudget.rate k - 5) := by
    change WordBudget.digits k + 1 ≤ _
    unfold WordBudget.rate
    omega
  have h4 : 4*quota k ≤ κ^5 := Nat.mul_div_le _ _
  unfold PrecisionBudget.limit WordBudget.budget
  calc
    _ ≤ 4*(WordBudget.rate k - 5)*quota k := Nat.mul_le_mul_right _ h3
    _ = (WordBudget.rate k - 5)*(4*quota k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h4

/-- Each flag is charged one column budget. This is an upper bound on
the number of exceptions. Reads of an exceptional column are unrestricted. -/
def Exceptions (n j r : ℕ) (F : offer) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (f : I → (Fn)),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, Builds S {f i} n ∧ ∃ H : Flags, Cheap k H j ∧ WordFlags.Runs k H (f i) ∧
      ∀ x, f i x = true → (H x).card * WordBudget.budget k ≤ r) ∧
    ∀ X, Sketch.accept (F X) = ∑ i, w i * Sketch.accept (pure (f i X))

def Either (n j r : ℕ) (F : offer) := Total k n j r F ∨ Exceptions k n j r F

theorem flagged (hk : 2^18 ≤ κ) {n j r a d : ℕ}
    (hr : 8*r*(SparseCover.size d (allowance a k))^2 ≤ (allowance a k+1)*L*κ^15)
    (F : offer) (h : Either k n j r F) :
    SparseSelect.Flagged k a d n j (PrecisionBudget.charge k + WordBudget.error k) F := by
  have hn : 48 ≤ k := by norm_num at hk; omega
  have hp : 0 ≤ PrecisionBudget.charge k := by
    unfold PrecisionBudget.charge NativeParity.bound NativeHalf.loss
    positivity
  rcases h with ⟨I,hI,w,f,hw,ht,hf,he⟩ | ⟨I,hI,w,f,hw,ht,hf,he⟩
  · refine ⟨I,hI,w,f,hw,ht,?_,he⟩
    intro l
    obtain ⟨hc,V,hv,hu,hg⟩ := hf l
    refine ⟨hc,marks k V,hg,?_,?_⟩
    · exact fun A z hz ↦ (restore k hn hv A z hz).trans
        (le_add_of_nonneg_right (WordFlags.nonnegative k))
    intro x hx
    exact few k (by omega) _ ((PrecisionGates.count_heavy _ _).trans (hu x hx)) hr
  refine ⟨I,hI,w,f,hw,ht,?_,he⟩
  intro l
  obtain ⟨hc,H,hg,hu,hh⟩ := hf l
  refine ⟨hc,H,hg,?_,?_⟩
  · have hkk : 2^15 ≤ κ := (by decide : 2^15 ≤ 2^18).trans hk
    exact fun A z hz ↦ ((hu.check k).restores k hkk A z hz).trans (le_add_of_nonneg_left hp)
  intro x hx
  exact few k (by omega) _ ((Nat.mul_le_mul_left _ (words k hk)).trans (hh x hx)) hr

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseReads
