import FormalProof4FHE.LWE.GSWOneCircularGateExpansionBound
import FormalProof4FHE.LWE.GSWOneCircularFormulaGameSecurity

/-! # From the stored GSW wires to read-once mask tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WireFormula
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Finset
open MaskWave WaveEnergy MaskFormula FormulaEstimate
open FormulaTest (Runs Tests)
open OnePass GateExpansion
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (bit word)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "P" => publicSamples k
local notation "Obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := N) (p := P)
local notation "S" => StoredParity.Circuit.wires k
local notation "Tr" => Shape (dimension k) (count k) (width k)
local notation "ViewK" => StoredParity.Circuit.View k
local notation "Sig" => StoredParity.Circuit.View k → Bool
local notation "Addr" => Index (dimension k) (count k) (width k)
local notation "Lab" => Slot (dimension k) (count k) (width k)
local notation "Used" => Finset (StoredParity.Circuit.View k → Bool)
local notation "Fn" => HelperEntropy.Observation k → ℝ
local notation "Shift" => Bits (dimension k) → (Fin (count k) → ZMod (modulus k))

/-! ## Reading one bit from the stored public rows and controls -/

def wire (i : Addr) (v : ViewK) : Bool :=
  bit i (readView (native k) (maskingView (native k) v))

def mask (x : Lab) : Sig := wire k (some x.1,x.2)

theorem wire_save (i : Addr) (X : Obs) : wire k i (save X) = bit i X := by
  rw [wire,readView_storeTranscript]

theorem mask_save (x : Lab) (X : Obs) : mask k x (save X) = FormulaTest.bit x X := by
  simp only [mask,wire_save,bit,word,BitVec.getLsbD_ofNat,decide_eq_true x.2.2.isLt,
    Bool.true_and,FormulaTest.bit]

theorem wires_eq : S = Set.range (wire k) := by
  ext a
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,⟨i,rfl⟩,rfl⟩

noncomputable local instance (priority := high) : DecidableEq (Sig) :=
  fun _ _ ↦ Classical.propDecidable _

def Tracks (V : Used) (A : Tr) : Prop :=
  ∀ x, uses x A ≤ if mask k x ∈ V then 1 else 0

theorem Tracks.reads {V : Used} {A : Tr} (h : Tracks k V A) : Reads 1 A := by
  intro x
  refine (h x).trans ?_
  split <;> omega

theorem Tracks.pair {U V : Used} {A B : Tr} (ha : Tracks k U A) (hb : Tracks k V B)
    (hd : Disjoint U V) : Tracks k (U ∪ V) (.pair A B) := by
  intro x
  rw [uses]
  refine (Nat.add_le_add (ha x) (hb x)).trans ?_
  by_cases hu : mask k x ∈ U
  · have hv : mask k x ∉ V := fun h ↦ disjoint_left.mp hd hu h
    simp [hu,hv]
  simp [hu]

theorem primitive (a : Sig) (ha : a ∈ S) :
    ∃ A : Tr, Tracks k {a} A ∧ Runs Bool A (fun X ↦ a (save X)) := by
  rw [wires_eq] at ha
  obtain ⟨⟨i,j,t⟩,rfl⟩ := ha
  cases i with
  | none =>
    refine ⟨.free,fun x ↦ by simp [uses],?_⟩
    simp only [wire_save,bit]
    exact .free (fun y ↦ (word W (y j)).getLsbD t)
  | some i =>
    refine ⟨.read (i,j,t),?_,?_⟩
    · intro x
      by_cases he : x = (i,j,t)
      · subst x
        simp [uses,mask]
      simp [uses,he]
    have he : wire k (some i,j,t) = mask k (i,j,t) := rfl
    simp only [he,mask_save]
    exact .read _ (fun _ b ↦ b)

/-! ## Converting an expansion leaf to a mask formula -/

noncomputable def value (f : Sig) : Fn :=
  fun X ↦ if f (save X) then 1 else 0

theorem leaf {V : Used} (hv : (↑V : Signals ViewK) ⊆ S) {t} (ht : Once V t) :
    ∃ A : Tr, Reads 1 A ∧ Tests Bool A (value k (fun v ↦ t (inputs v))) := by
  suffices ∃ A : Tr, Tracks k V A ∧ Runs Bool A (fun X ↦ t (inputs (save X))) by
    obtain ⟨A,hA,hf⟩ := this
    exact ⟨A,hA.reads k,_,hf,fun _ b ↦ b,rfl⟩
  induction ht with
  | const b => exact ⟨.free,fun x ↦ by simp [uses],.free (fun _ ↦ b)⟩
  | atom a => exact primitive k a (hv (mem_singleton_self _))
  | @gate U V _ _ _ _ hd p ih jh =>
    rw [coe_union,Set.union_subset_iff] at hv
    obtain ⟨A,hA,hf⟩ := ih hv.1
    obtain ⟨B,hB,hg⟩ := jh hv.2
    exact ⟨.pair A B,hA.pair k hB hd,hf.pair hg (fun _ ↦ p)⟩

theorem additive (z : Shift) (a b c : Sig) (h : ∀ x, (if c x then (1:ℝ) else 0) =
    (if a x then 1 else 0) + (if b x then 1 else 0)) :
    deviation z (value k c) ≤ deviation z (value k a) + deviation z (value k b) := by
  have he (X : Obs) : value k c X = value k a X + value k b X := h _
  unfold deviation
  rw [← expect_add_distrib]
  refine expect_le_expect fun s _ ↦ ?_
  simp only [he,expect_add_distrib,add_sub_add_comm]
  exact abs_add_le _ _

/-- A size-g circuit needing s distinct inputs incurs at most 2^(g+1-s)
times a bound for read-once formulas. -/
theorem reduction {g s b : ℕ} {f : Sig} (h : Builds S {f} g)
    (hs : Needs S f s) (hb : g+1 ≤ s+b) (z : Shift) {ε : ℝ} (hp : 0 ≤ ε)
    (hf : ∀ (A : Tr), Reads 1 A → ∀ F : Fn, Tests Bool A F → deviation z F ≤ ε) :
    deviation z (value k f) ≤ 2^b*ε := by
  refine GateExpansion.estimate h hs hb (fun a ↦ deviation z (value k a)) hp ?_
    (additive k z)
  intro V hv t ht
  obtain ⟨A,hA,hg⟩ := leaf k hv ht
  exact hf A hA _ hg

end

end FormalProof4FHE.LWE.GSWOneCircular.WireFormula
