import FormalProof4FHE.LWE.GSWOneCircularBlockWaveBound

/-! # Gate bounds for probing a full stored key twice -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProbeGates
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Finset
open MaskWave WaveEnergy
open FormulaGame (payoff)
open ConcreteBudget (keyBits)
open WireFormula (wire wire_save wires_eq)
open BlockWave (Implements)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "P" => publicSamples k
local notation "Obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := N) (p := P)
local notation "S" => StoredParity.Circuit.wires k
local notation "Col" => Fin (count k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "view" => StoredParity.Circuit.View k
local notation "Addr" => Index (dimension k) (count k) (width k)
local notation "Body" => (Fin (count k) → ZMod (modulus k))
local notation "iid" => ProbComp.sampleIID (count k) (fresh k)
local notation "Fn" => HelperEntropy.Observation k → ℝ
local notation "Sig" => StoredParity.Circuit.View k → Bool

/-! ## Implementing mask probes on stored inputs -/

def loadView (v : view) : Obs := readView (native k) (maskingView (native k) v)

def change (j : Col) (t : ℕ) (U : Rows) (v : view) : view :=
  save (act j t U (loadView k v))

def tapped (j : Col) (t : ℕ) (U : Rows) (i : Addr) :=
  ∃ r ∈ U, i.1 = some r ∧ i.2.1 = j ∧ t = i.2.2.val

theorem wire_act (j : Col) {t : ℕ} (ht : t < W) (U : Rows) (i : Addr) (X : Obs) :
    wire k i (save (act j t U X)) =
      (wire k i (save X) ^^ decide (tapped k j t U i)) := by
  obtain ⟨a,b,d⟩ := i
  have hq : modulus k = 2^W := by unfold modulus width; rfl
  cases a with
  | none => simp [wire_save,act,bit,tapped]
  | some a =>
    simp only [wire_save,act,bit,word,BitVec.getLsbD_ofNat,decide_eq_true d.isLt,
      Bool.true_and,tapped,Option.some.injEq]
    by_cases hh : a ∈ U ∧ b = j
    · obtain ⟨hu,rfl⟩ := hh
      simp [MaskPrecision.at_row b t U X.1 a hu,MaskPrecision.flip_bit hq ht,hu]
    rw [MaskPrecision.elsewhere j t U X.1 hh]
    by_cases ha : a ∈ U
    · simp [ha,show b ≠ j from fun he ↦ hh ⟨ha,he⟩]
    simp [ha]

theorem wiring (j : Col) {t : ℕ} (ht : t < W) (U : Rows) (i : Addr) :
    Builds S {wire k i ∘ change k j t U} 1 := by
  have hw : wire k i ∈ S := by rw [wires_eq]; exact ⟨i,rfl⟩
  have he : wire k i ∘ change k j t U =
      fun v ↦ (wire k i v ^^ decide (tapped k j t U i)) := by
    funext v
    rw [Function.comp_apply,change,wire_act k j ht,wire_save]
    rfl
  rw [he]
  exact Builds.gate hw hw (fun x _ ↦ x ^^ decide (tapped k j t U i))

theorem rewire (j : Col) {t : ℕ} (ht : t < W) (U : Rows) :
    Builds S (pull (change k j t U) S) (keyBits k) := by
  have h := bank _ (wiring k j ht U)
  rw [KeyLinear.count_bits,mul_one] at h
  rw [show pull (change k j t U) S = Set.range (fun i ↦ wire k i ∘ change k j t U) by
    rw [wires_eq,pull,← Set.range_comp]
    rfl]
  exact h

theorem commute (i j : Col) {t v : ℕ} (ht : t < W) (hv : v < W)
    (U V : Rows) (X : Obs) :
    act i t U (act j v V X) = act j v V (act i t U X) := by
  have hq : modulus k = 2^W := by unfold modulus width; rfl
  refine Prod.ext ?_ rfl
  ext r c
  simp only [act,MaskPrecision.changeRows,Matrix.of_apply]
  split_ifs <;> try rfl
  apply ZMod.val_injective
  simp only [MaskPrecision.flip_val hq ht,MaskPrecision.flip_val hq hv]
  rw [Nat.xor_assoc,Nat.xor_comm (2^v),Nat.xor_assoc]

/-! ## One conjunction after two rewired copies of the circuit -/

noncomputable def output (f : Sig) : Fn := payoff k (fun v ↦ pure (f v))

theorem bounded (f : Sig) : Bounded (output k f) := by
  intro X
  unfold output payoff
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one

theorem implements {b : ℕ} {p : Polynomial ℕ} {f : Sig}
    (h : Builds S {f} b) (hb : b ≤ p.eval k) :
    Implements k p (output k f) := by
  refine ⟨fun v ↦ pure (f v),?_,rfl⟩
  exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,fun _ ↦ zero_le_one,by simp,
    fun _ ↦ h.budget hb,fun _ ↦ by simp⟩

def pair (j : Col) (t : ℕ) (U V : Rows) (f : Sig) : Sig := fun v ↦
  f (change k j t U v) && f (change k j t V v)

theorem pair_eq (j : Col) (t : ℕ) (U V : Rows) (f : Sig) :
    output k (pair k j t U V f) = cross j t (output k f) U V := by
  funext X
  simp only [output,payoff,pair,change,loadView,readView_storeTranscript,WaveEnergy.cross]
  exact and_eq _ _

def cost (b : ℕ) := 2*(keyBits k + b)+1

theorem pair_gates {b : ℕ} {f : Sig} (h : Builds S {f} b)
    (j : Col) {t : ℕ} (ht : t < W) (U V : Rows) :
    Builds S {pair k j t U V f} (cost k b) := by
  have he (Z : Rows) : Builds S {f ∘ change k j t Z} (keyBits k+b) := by
    have hh := h.subst (change k j t Z)
    rw [show pull _ {f} = {f ∘ change k j t Z} from Set.image_singleton] at hh
    exact (rewire k j ht Z).series hh
  rw [cost,two_mul]
  exact combine (he U) (he V) (· && ·)

def Quiet (j : Col) (t : ℕ) (U : Rows) (F : Fn) :=
  ∀ X, ∀ V ∈ U.powerset, F (act j t V X) = F X

theorem quiet_move {j : Col} {t : ℕ} {U : Rows} {F : Fn} (h : Quiet k j t U F) (y : Body) :
    Quiet k j t U (BlockWave.prepared k F y) := by
  intro X V hv
  refine congrArg (expectation iid) (funext fun e ↦ ?_)
  exact h (X.1,X.2+e+y) V hv

theorem quiet_cross {j : Col} {t : ℕ} {U : Rows} {F : Fn} (h : Quiet k j t U F)
    (ht : t < W) (i : Col) {v : ℕ} (hv : v < W) (B C : Rows) :
    Quiet k j t U (cross i v F B C) := by
  intro X V he
  rw [WaveEnergy.cross,WaveEnergy.cross,commute k i j hv ht,commute k i j hv ht,h _ V he,h _ V he]

end

end FormalProof4FHE.LWE.GSWOneCircular.ProbeGates
