import FormalProof4FHE.LWE.GSWOneCircularTightGateSecurity

/-! # A linear-size observer that needs every stored GSW input bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WholeParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Finset
open MaskWave WaveEnergy MaskFormula FormulaEstimate
open DigitSlice (Secure)
open OnePass GateExpansion
open ConcreteBudget (keyBits)
open WireFormula (wire wire_save wires_eq)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (word bit)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "P" => publicSamples k
local notation "Obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := N) (p := P)
local notation "S" => StoredParity.Circuit.wires k
local notation "R" => ZMod (modulus k)
local notation "Sig" => StoredParity.Circuit.View k → Bool
local notation "Addr" => Index (dimension k) (count k) (width k)
local notation "ViewK" => StoredParity.Circuit.View k

/-! ## A stored view for every single bit position -/

def point (i : Addr) : Obs :=
  let u : R := ((2^i.2.2.val : ℕ) : R)
  (Matrix.of fun r j ↦ if i.1 = some r ∧ i.2.1 = j then u else 0,
    fun j ↦ if i.1 = none ∧ i.2.1 = j then u else 0)

theorem wire_zero (i : Addr) : wire k i (save 0) = false := by
  obtain ⟨r,j,t⟩ := i
  cases r <;> simp [wire_save,bit,word]

theorem wire_point (i l : Addr) :
    wire k l (save (point k i)) = decide (i = l) := by
  obtain ⟨a,b,t⟩ := i
  obtain ⟨u,v,h⟩ := l
  have ht : (2:ℕ)^t.val < modulus k := by
    unfold modulus
    exact Nat.pow_lt_pow_right (by decide) t.isLt
  rw [wire_save]
  cases u <;> simp only [bit,point,Matrix.of_apply,word,BitVec.getLsbD_ofNat,
    decide_eq_true h.isLt,Bool.true_and,Prod.mk.injEq] <;>
    split <;> simp only [ZMod.val_zero,ZMod.val_natCast_of_lt ht,Nat.testBit_two_pow,Fin.val_inj] <;>
    simp_all

theorem injective : Function.Injective (wire k) := by
  intro i j he
  have hh := congrFun he (save (point k i))
  simpa only [wire_point,decide_true,eq_comm (a := true),decide_eq_true_eq] using hh

theorem sensitivity {f : Sig} (h : ∀ i, f (save 0) ≠ f (save (point k i))) :
    Needs S f (keyBits k) := by
  intro V hv hd
  have hm (i : Addr) : wire k i ∈ V := by
    by_contra hn
    apply h i
    refine hd _ _ fun a ha ↦ ?_
    obtain ⟨l,rfl⟩ := (wires_eq k) ▸ (hv ha : a ∈ S)
    have hl : i ≠ l := fun he ↦ hn (he.symm ▸ ha)
    rw [wire_zero,wire_point,decide_eq_false hl]
  have hs : univ.image (wire k) ⊆ V := image_subset_iff.mpr fun i _ ↦ hm i
  have hc := card_le_card hs
  rwa [card_image_of_injective _ (injective k),card_univ,KeyLinear.count_bits] at hc

/-! ## An observer depending on every mask and response bit -/

def parity (A : Finset Addr) (v : ViewK) : Bool :=
  decide ((∑ i ∈ A, (wire k i v).toNat) % 2 = 1)

theorem insert_bit (A : Finset Addr) (i : Addr) (hi : i ∉ A) (v : ViewK) :
    parity k (insert i A) v = (wire k i v ^^ parity k A v) := by
  unfold parity
  rw [sum_insert hi]
  cases h : wire k i v
  · simp
  generalize (∑ j ∈ A, (wire k j v).toNat) = u
  by_cases hm : u % 2 = 1
  · have hn : (1+u) % 2 ≠ 1 := by omega
    simp [hm,hn]
  have hn : (1+u) % 2 = 1 := by omega
  simp [hm,hn]

theorem gates (A : Finset Addr) : Builds S {parity k A} A.card := by
  induction A using Finset.induction_on with
  | empty =>
    have he : parity k ∅ = fun _ ↦ false := by funext v; simp [parity]
    rw [he,card_empty]
    exact Builds.constant _ _
  | @insert i A hi ih =>
    have hw : wire k i ∈ S := by rw [wires_eq]; exact ⟨i,rfl⟩
    have hs := combine (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single hw)
      ih Bool.xor
    rw [zero_add] at hs
    rw [card_insert_of_notMem hi,show parity k (insert i A) =
      fun v ↦ (wire k i v ^^ parity k A v) from funext (insert_bit k A i hi)]
    exact hs

theorem all_bits : Needs S (parity k univ) (keyBits k) := by
  apply sensitivity
  intro i
  have he (j : Addr) : (wire k j (save (point k i))).toNat = if i = j then 1 else 0 := by
    rw [wire_point]
    split <;> simp_all
  simp only [parity,wire_zero,Bool.toNat_false,sum_const_zero,he,sum_ite_eq,mem_univ,ite_true]
  decide

theorem size : Builds S {parity k univ} (keyBits k) := by
  simpa only [card_univ,KeyLinear.count_bits] using gates k univ

theorem lower {g : ℕ} (hg : Builds S {parity k univ} g) : keyBits k ≤ g+1 := by
  obtain ⟨V,hv,hc,he⟩ := GateExpansion.circuit hg
  exact (all_bits k V hv (fun _ _ hh ↦ he.agree hh)).trans hc

theorem family : KeyLinear.Linear (fun i v ↦ pure (parity i univ v)) ∧
    Secure fresh (fun i v ↦ pure (parity i univ v)) := by
  apply TightGate.full_support 0 (fun i ↦ parity i univ)
  exact Eventually.of_forall fun i ↦ by simpa using And.intro (size i) (all_bits i)

end

end FormalProof4FHE.LWE.GSWOneCircular.WholeParity
