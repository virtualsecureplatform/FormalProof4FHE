import FormalProof4FHE.LWE.GSWOneCircularPivotSpectrumSecurity

/-! # Changing the forced bits of a normalized batch -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PivotSpectrum
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open NativeSpan (mass applyRow matrix_kernel weighted)
open WalshProduct (energy factor signal)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open NativeWindow (prepare sample)
open OrientationResidual (residual)
open OrientationBudget (rounds ratio)

/-! ## The set of possible normalized views is itself invariant -/

section

open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open ProjectionCells (response)
open ProjectionSize (low)
open HelperEntropy (exchange)
open NativeOrientation (act)
open NativeBias (pay)

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k

local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
open NativePivot (place write)
open NativeOrientation (select pivot normal)
open NativeShift (owner)
open NativeBias (pattern)
open Tangent.Clique.Direct.Complement (flipRaw negateRows indicator flag)
open GSWQuadraticPreimageGSW

theorem equation (b : Ks) (X : Obs) :
    prepare k b X = act k b (place k allBits b X) := by
  rw [NativeWindow.prepare,normal,NativeDisclosure.select_place]

theorem zero (b : Ks) (X : Obs) (i : Fin N) :
    ((prepare k b X).1 i (pivot k i)).val % 2 = 0 := by
  have h := congrFun (NativeOrientation.select_normal k (place k allBits b X)) i
  change decide (((prepare k b X).1 i (pivot k i)).val % 2 = 1) = false at h
  have h₀ := of_decide_eq_false h
  omega

theorem masked (c b : Ks) (X : Obs) :
    place k allBits c (prepare k b X) = act k b (place k allBits (combine c b) X) := by
  refine Prod.ext ?_ ?_
  · ext i j
    rw [NativePivot.place_word]
    by_cases h : j = pivot k i
    · subst j
      rw [ite_eq_left (show i ∈ allBits ∧ pivot k i = pivot k i from ⟨Finset.mem_univ _,rfl⟩),
        NativeWindow.write_eq,zero,equation,NativeOrientation.pivot_act,NativeOrientation.pivot_act]
      simp only [NativePivot.place_word,Finset.mem_univ,and_self,ite_true,NativeWindow.write_eq]
      cases hb : b i <;> cases hc : c i <;> simp [Parity.combine,hb,hc]
    rw [ite_eq_right (fun hh ↦ h hh.2),equation]
    change Tangent.Clique.Direct.Flip.reflect _ ((place k allBits b X).1 i j) + _ =
      Tangent.Clique.Direct.Flip.reflect _ ((place k allBits (combine c b) X).1 i j) + _
    rw [NativePivot.place_word,NativePivot.place_word,ite_eq_right (fun hh ↦ h hh.2),
      ite_eq_right (fun hh ↦ h hh.2)]
  · rw [equation]
    rfl

theorem compose (c b : Ks) (X : Obs) :
    prepare k c (prepare k b X) = prepare k (combine c b) X := by
  rw [equation k c,masked,NativeOrientation.act_add,equation]

def views (X : Obs) := Set.range fun b ↦ prepare k b X

theorem same_views (b : Ks) (X : Obs) : views k (prepare k b X) = views k X := by
  ext Z
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨combine c b,(compose k c b X).symm⟩
  rintro ⟨c,rfl⟩
  refine ⟨combine c b,?_⟩
  simp only [compose]
  have he : combine (combine c b) b = c := by
    funext i
    simp [Parity.combine]
  rw [he]

end

/-! ## The public columns and the controls selected by their owner -/

section

open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open ProjectionCells (response)
open ProjectionSize (low)
open HelperEntropy (exchange)
open NativeOrientation (act)
open NativeBias (pay)

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k

local notation "M" => count k
local notation "pub" => publicSamples k
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "row" => publicColumn (native k) (n := N) (p := pub)
open NativePivot (place write)
open NativeOrientation (select pivot normal)
open NativeShift (owner)
open NativeBias (pattern)
open Tangent.Clique.Direct.Complement (flipRaw negateRows indicator flag)
open GSWQuadraticPreimageGSW

def column (X : Obs) (c : Fin M) := (fun i ↦ X.1 i c,X.2 c)

def Agrees (c : Fin M) (a b : Ks) := ∀ i, owner k c = some i → a i = b i

theorem at_pivot (i : Fin N) : owner k (pivot k i) = some i := by
  simp [NativeShift.owner,NativeOrientation.pivot]

theorem common (a b : Ks) (c : Fin M) (h : Agrees k c a b) :
    jointMessages (native k) (p := pub) a c = jointMessages (native k) (p := pub) b c ∧
    flag (native k) pub (pattern a) c = flag (native k) pub (pattern b) c := by
  revert h
  refine Fin.addCases (m := pub) (n := N*((N+1)*(native k).levels))
    (fun _ ↦ ?_) (fun l ↦ ?_) c
  · simp [jointMessages,Tangent.Clique.Direct.Complement.flag]
  · intro h
    let i := (selfKeyPosition N (native k).levels l).1
    have he : owner k (Fin.natAdd pub l) = some i := by simp [NativeShift.owner,i]
    have ht := h i he
    refine ⟨NativeShift.owner_message k i a b ht _ (.inr he),?_⟩
    unfold i at ht
    simp [Tangent.Clique.Direct.Complement.flag,NativeBias.pattern,ht]

theorem prepared_column (a b : Ks) (X : Obs) (c : Fin M) (h : Agrees k c a b) :
    column k (prepare k a X) c = column k (prepare k b X) c := by
  obtain ⟨hm,hf⟩ := common k a b c h
  have hp (i : Fin N) :
      (place k allBits a X).1 i c = (place k allBits b X).1 i c := by
    rw [NativePivot.place_word,NativePivot.place_word]
    split
    next ht => rw [h i (ht.2.symm ▸ at_pivot k i)]
    rfl
  rw [equation,equation]
  refine Prod.ext ?_ ?_
  · funext i
    let cell := fun z : Ks ↦ Tangent.Clique.Direct.Flip.reflect
      (flag (native k) pub (pattern z) c) ((place k allBits z X).1 i c) +
      (stamp (native k) pub (indicator (pattern z))).1 i c
    change cell a = cell b
    simp [cell,stamp,maskShift,NativeOrientation.indicate,hm,hf,hp]
  · simp [column,act,flipRaw,negateRows,stamp,NativeOrientation.indicate,bodyShift,hm,hf,
      NativePivot.place]

theorem public_column (a b : Ks) (X : Obs) (i : Fin pub) :
    column k (prepare k a X) (row i) = column k (prepare k b X) (row i) := by
  apply prepared_column
  intro j hj
  simp [NativeShift.owner,publicColumn] at hj

end

end FormalProof4FHE.LWE.GSWOneCircular.PivotSpectrum
