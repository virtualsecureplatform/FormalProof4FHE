import FormalProof4FHE.LWE.GSWOneCircularAdaptiveFormulaSecurity

/-! # Arbitrary shared processing of exterior rows and all GSW responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExteriorGate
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
open WaveSection (restrict)
open Restriction (masks Masks)
open WireFormula (wire_save wires_eq mask mask_save value)

section

variable (k : ℕ) {a l : ℕ}
local notation "N" => dimension k
local notation "P" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := P)
local notation "S" => StoredParity.Circuit.wires k
local notation "ViewK" => StoredParity.Circuit.View k
local notation "Sig" => StoredParity.Circuit.View k → Bool
local notation "Local" => BatchTranscript (ZMod (modulus k)) a (count k)
local notation "Part" => Fin a ⊕ Fin l ≃ Fin (dimension k)
local notation "Out" => Masks (modulus k) l (count k)
local notation "Loc" => Slot a (count k) (width k)
local notation "SetS" => Signals (StoredParity.Circuit.View k)
local notation "Used" => Finset (StoredParity.Circuit.View k → Bool)
local notation "LocalTree" => Shape a (count k) (width k)

/-! ## Signals independent of the selected mask rows -/

def install (e : Part) (B : Out) (X : Local) : ViewK :=
  save (masks e (X.1,B),X.2)

def side (e : Part) : SetS :=
  {f | ∀ B : Out, ∀ X Y : Local, X.2 = Y.2 → f (install k e B X) = f (install k e B Y)}

def exterior (e : Part) : SetS := S ∩ side k e

def localBit (e : Part) (x : Loc) : Sig := mask k (e (.inl x.1),x.2)

theorem bit_eq (e : Part) (x : Loc) (X : Local) (B : Out) :
    localBit k e x (install k e B X) = FormulaTest.bit x X := by
  rw [localBit,install,mask_save]
  have he : masks e (X.1,B) (e (.inl x.1)) = X.1 x.1 := by
    change Restriction.join e _ (X.1,B) _ = _
    simp [Restriction.join]
    rfl
  simp only [FormulaTest.bit,he]

theorem all_wires (e : Part) : S ⊆ side k e ∪ Set.range (localBit k e) := by
  rw [wires_eq]
  rintro _ ⟨⟨i,j,t⟩,rfl⟩
  cases i with
  | none =>
    left
    intro B X Y h
    simp only [install,wire_save,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.bit,h]
  | some i =>
    obtain ⟨u,rfl⟩ := e.surjective i
    cases u with
    | inl u => exact Or.inr ⟨(u,j,t),rfl⟩
    | inr u =>
      left
      intro B X Y _
      have he (Z : Local) : masks e (Z.1,B) (e (.inr u)) = B u := by
        change Restriction.join e _ (Z.1,B) _ = _
        simp [Restriction.join]
        rfl
      simp only [install,wire_save,Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.bit,he]

theorem side_outputs (e : Part) {T : SetS} {g : ℕ} (h : Builds (exterior k e) T g) :
    T ⊆ side k e := by
  intro f hf B X Y he
  have hh := h.series (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single hf)
  obtain ⟨V,hv,_,hx⟩ := GateExpansion.circuit hh
  exact hx.agree (fun i hi ↦ (hv hi).2 B X Y he)

theorem compose (e : Part) {T : SetS} {g u : ℕ} {f : Sig}
    (h : Builds (exterior k e) T g) (hf : Builds (T ∪ S) {f} u) :
    Builds S {f} (g+u) := by
  have hh : Builds S T g := by
    simpa only [zero_add] using (Builds.wires (Set.inter_subset_left : exterior k e ⊆ S)).series h
  simpa only [add_zero] using (hh.parallel (.wires (Set.Subset.refl S))).series hf

/-! ## Allowing an arbitrary shared circuit on the exterior -/

noncomputable local instance (priority := high) : DecidableEq (Sig) :=
  fun _ _ ↦ Classical.propDecidable _

def Occurs (e : Part) (V : Used) (A : LocalTree) : Prop :=
  ∀ x, uses x A ≤ if localBit k e x ∈ V then 1 else 0

theorem Occurs.reads {e : Part} {V : Used} {A : LocalTree} (h : Occurs k e V A) :
    Reads 1 A := fun x ↦ (h x).trans (by split <;> omega)

theorem Occurs.pair {e : Part} {U V : Used} {A B : LocalTree} (ha : Occurs k e U A)
    (hb : Occurs k e V B) (hd : Disjoint U V) : Occurs k e (U ∪ V) (.pair A B) := by
  intro x
  rw [uses]
  refine (Nat.add_le_add (ha x) (hb x)).trans ?_
  by_cases hu : localBit k e x ∈ U
  · have hv : localBit k e x ∉ V := fun h ↦ disjoint_left.mp hd hu h
    simp [hu,hv]
  simp [hu]

theorem primitive {e : Part} (B : Out) {f : Sig}
    (h : f ∈ side k e ∪ Set.range (localBit k e)) :
    ∃ A : LocalTree, Occurs k e {f} A ∧ Runs Bool A (fun X ↦ f (install k e B X)) := by
  rcases h with h | ⟨x,rfl⟩
  · refine ⟨.free,fun _ ↦ by simp [uses],?_⟩
    have he : (fun X ↦ f (install k e B X)) = fun X ↦ f (install k e B (0,X.2)) :=
      funext fun X ↦ h B X (0,X.2) rfl
    rw [he]
    exact .free (fun y ↦ f (install k e B (0,y)))
  refine ⟨.read x,?_,?_⟩
  · intro y
    by_cases he : y = x
    · subst y; simp [uses]
    simp [uses,he]
  simp only [bit_eq]
  exact .read _ (fun _ b ↦ b)

theorem leaf {e : Part} (B : Out) {T : SetS} (hs : T ⊆ side k e)
    {V : Used} (hv : (↑V : SetS) ⊆ T ∪ S) {t} (ht : Once V t) :
    ∃ A : LocalTree, Reads 1 A ∧
      Tests Bool A (restrict e B (value k (fun v ↦ t (inputs v)))) := by
  suffices ∃ A : LocalTree, Occurs k e V A ∧
      Runs Bool A (fun X ↦ t (inputs (install k e B X))) by
    obtain ⟨A,hA,hf⟩ := this
    exact ⟨A,hA.reads k,_,hf,fun _ b ↦ b,rfl⟩
  induction ht with
  | const b => exact ⟨.free,fun _ ↦ by simp [uses],.free (fun _ ↦ b)⟩
  | atom f =>
    refine primitive k B ?_
    rcases hv (mem_singleton_self f) with h | h
    · exact Or.inl (hs h)
    exact all_wires k e h
  | gate _ _ hd p ih jh =>
    rw [coe_union,Set.union_subset_iff] at hv
    obtain ⟨A,hA,hf⟩ := ih hv.1
    obtain ⟨D,hD,hg⟩ := jh hv.2
    exact ⟨.pair A D,hA.pair k hD hd,hf.pair hg (fun _ ↦ p)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ExteriorGate
