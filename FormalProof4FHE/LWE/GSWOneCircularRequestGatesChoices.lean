import FormalProof4FHE.LWE.GSWOneCircularRowRequestsSecurity

/-! # Address circuits for the adaptive row assignment -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RequestGates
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open RowRequests
open IntervalCover.Circuit.Gates.Validation (every)

/-! ## Predicate circuits and bounded quantification -/

section

variable {X : Type} {S : Signals X} {r b n m t u l : ℕ}
local notation "Idx" => Fin n

def Gate (S : Signals X) (p : X → Prop) (b : ℕ) :=
  ∃ f : X → Bool, Builds S {f} b ∧ ∀ x, f x = true ↔ p x

variable {p q : X → Prop}

theorem Gate.of_builds {f : X → Bool} (h : Builds S {f} b) :
    Gate S (fun x ↦ f x = true) b := ⟨_,h,fun _ ↦ Iff.rfl⟩

theorem Gate.transport (h : Gate S p b) (e : ∀ x, p x ↔ q x) : Gate S q b := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun x ↦ (he x).trans (e x)⟩

theorem Gate.out (h : Gate S p b) [DecidablePred p] :
    Builds S {fun x ↦ decide (p x)} b := by
  obtain ⟨f,hf,he⟩ := h
  rwa [show (fun x ↦ decide (p x)) = f by
    funext x
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (he x).symm]

theorem Gate.budget (h : Gate S p r) (hle : r ≤ b) : Gate S p b := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf.budget hle,he⟩

theorem fixed (p : Prop) : Gate S (fun _ ↦ p) 0 :=
  ⟨_,Builds.constant _ (decide p),fun _ ↦ decide_eq_true_iff⟩

theorem Gate.neg (h : Gate S p b) : Gate S (fun x ↦ ¬p x) (b+1) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨_,combine hf (Builds.constant _ false) (fun y _ ↦ !y),fun x ↦ ?_⟩
  simp [← he x]

theorem Gate.conj (h : Gate S p b) (e : Gate S q r) :
    Gate S (fun x ↦ p x ∧ q x) (b+r+1) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨z,hz,ht⟩ := e
  refine ⟨_,combine hf hz (· && ·),fun x ↦ ?_⟩
  simp [he,ht]

theorem Gate.disj (h : Gate S p b) (e : Gate S q r) :
    Gate S (fun x ↦ p x ∨ q x) (b+r+1) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨z,hz,ht⟩ := e
  refine ⟨_,combine hf hz (· || ·),fun x ↦ ?_⟩
  simp [he,ht]

theorem allFin (P : Idx → X → Prop) (h : ∀ i, Gate S (P i) b) :
    Gate S (fun x ↦ ∀ i, P i x) (n*(b+1)) := by
  have hg := every P (fun i ↦ (h i).out)
  rw [Fintype.card_fin] at hg
  exact ⟨_,hg,fun _ ↦ by simp⟩

def search (n b : ℕ) := n*(b+1+1)+1

theorem anyFin (P : Idx → X → Prop) (h : ∀ i, Gate S (P i) b) :
    Gate S (fun x ↦ ∃ i, P i x) (search n b) :=
  (allFin (fun i x ↦ ¬P i x) (fun i ↦ (h i).neg)).neg.transport (by simp)

end

/-! ## Testing whether a row is still available -/

section

variable {X : Type} {S : Signals X} {r b n m t u l : ℕ}
local notation "Idx" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Trace" => Fin t ↪ Fin n

theorem lookup (f : X → Idx) (p : Idx → X → Prop)
    (hf : ∀ j, Gate S (fun x ↦ f x = j) r) (hp : ∀ j, Gate S (p j) b) :
    Gate S (fun x ↦ p (f x) x) (search n (r+b+1)) := by
  have hh := anyFin (fun j x ↦ f x = j ∧ p j x) (fun j ↦ (hf j).conj (hp j))
  exact hh.transport (by simp)

variable (s : Bits n) (L : Fin u × Fin 1 × Bool ↪ Fin n)
variable (a : X → (Fin t ↪ Fin n)) (π : X → Equiv.Perm (Fin n))

def availableCost (n r : ℕ) :=
  search n (r+0+1) + (n*(0+(r+1)+1+1)+search n (0+0+1)+1)+1

def Addresses (S : Signals X) (a : X → Trace) (r : ℕ) :=
  ∀ i j, Gate S (fun x ↦ a x i = j) r

def Positions (S : Signals X) (π : X → Perm) (r : ℕ) :=
  ∀ i j, Gate S (fun x ↦ π x i = j) r

theorem available_gate (ht : t ≤ n) (ha : Addresses S a r) (hp : Positions S π 0)
    (i : Fin t) (j : Idx) :
    Gate S (fun x ↦ Available s L (a x) i (π x) j) (availableCost n r) := by
  have h₁ := lookup (fun x ↦ a x i) (fun z _ ↦ s j = s z) (ha i) (fun _ ↦ fixed _)
  have h₂ := allFin (fun h x ↦ ¬h < i ∨ ¬a x h = j)
    (fun h ↦ (fixed (¬h < i)).disj (ha h j).neg)
  have h₃ := lookup (fun x ↦ π x j) (fun z _ ↦ z ∉ Set.range L) (hp j) (fun _ ↦ fixed _)
  refine (h₁.conj ((h₂.budget (Nat.mul_le_mul_right _ ht)).conj h₃)).transport ?_
  intro x
  simp only [Available,imp_iff_not_or,ne_eq]

theorem pick_iff (α : Trace) (i : Fin t) (σ : Perm) (j : Idx) :
    pick s L α i σ = j ↔
      (Available s L α i σ j ∧ ∀ w, ¬Available s L α i σ w ∨ j ≤ w) ∨
      ((∀ w, ¬Available s L α i σ w) ∧ α i = j) := by
  let T := candidates s L α i σ
  have hm (v) : v ∈ T ↔ Available s L α i σ v := by simp [T,candidates]
  simp only [← hm]
  unfold pick
  by_cases h : T.Nonempty
  · obtain ⟨v,hv⟩ := h
    have hn : ¬ (∀ w, w ∉ T) := fun hw ↦ hw v hv
    rw [dite_eq_left (show T.Nonempty from ⟨v,hv⟩)]
    simp only [hn,false_and,or_false,← imp_iff_not_or]
    exact Finset.min'_eq_iff _ _ _
  have hn : ∀ w, w ∉ T := fun w hw ↦ h ⟨w,hw⟩
  rw [dite_eq_right h]
  simp [hn]

def pickCost (n r : ℕ) :=
  let z := availableCost n r
  z+n*(z+1+0+1+1)+1+(n*(z+1+1)+r+1)+1

theorem pick_gate (ht : t ≤ n) (ha : Addresses S a r) (hp : Positions S π 0)
    (i : Fin t) (j : Idx) :
    Gate S (fun x ↦ pick s L (a x) i (π x) = j) (pickCost n r) := by
  have h := available_gate s L a π ht ha hp i
  have h₁ := allFin (fun w x ↦ ¬Available s L (a x) i (π x) w ∨ j ≤ w)
    (fun w ↦ (h w).neg.disj (fixed _))
  have h₂ := allFin (fun w x ↦ ¬Available s L (a x) i (π x) w)
    (fun w ↦ (h w).neg)
  exact (((h j).conj h₁).disj (h₂.conj (ha i j))).transport
    (fun x ↦ (pick_iff s L _ _ _ _).symm)

def stepCost (n r : ℕ) := search n (r+search n (pickCost n r+0+1)+1)

theorem step_gate (ht : t ≤ n) (ha : Addresses S a r) (hp : Positions S π 0)
    (i : Fin t) :
    Positions S (fun x ↦ step s L (a x) i (π x)) (stepCost n r) := by
  intro j z
  have hh := pick_gate s L a π ht ha hp i
  exact lookup (r := r) (b := search n (pickCost n r+0+1)) (fun x ↦ a x i) (fun h x ↦
    π x (Equiv.swap h (pick s L (a x) i (π x)) j) = z)
    (ha i) (fun h ↦ lookup (r := pickCost n r) (b := 0) (fun x ↦ pick s L (a x) i (π x))
      (fun w x ↦ π x (Equiv.swap h w j) = z) hh (fun w ↦ hp _ _))

end

end FormalProof4FHE.LWE.GSWOneCircular.RequestGates
