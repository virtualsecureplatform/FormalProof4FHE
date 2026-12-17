import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationLocal

/-! # Independent permutations of the key coordinates and message indices -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

open GSWMixedStoredView
local notation "pp" => publicSamples k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pp)
local notation "C" => GSWQuadraticPreimageGSW.columns (native k) N
local notation "L" => TFHE.Gadget.Base.Parameters.levels (native k)
variable (π ρ : Equiv.Perm (Fin (dimension k)))

def tagPerm : Equiv.Perm (Fin (N+1)) :=
  (finSuccEquiv N).trans ((Equiv.optionCongr π).trans (finSuccEquiv N).symm)

def column : Fin M → Fin M := fun l ↦ Fin.addCases (publicColumn g) (fun j ↦
  let a := selfKeyPosition N L j
  Fin.natAdd pp (selfKeyColumn (ρ a.1) (tagPerm k π a.2.1) a.2.2)) l

local notation "pubAt" => publicColumn (native k) (n := N) (p := pp)
local notation "atDigit" => levelRow k

set_option backward.isDefEq.respectTransparency false in
theorem column_public (i : Fin pp) : column k π ρ (pubAt i) = pubAt i := by
  simp [column,publicColumn,count,errorCount]

set_option backward.isDefEq.respectTransparency false in
theorem column_control (u : Fin N) (v : Fin (N+1)) (l : Fin L) :
    column k π ρ (atDigit (u,v) l) = atDigit (ρ u,tagPerm k π v) l := by
  simp only [column,levelRow,count,errorCount,Fin.addCases_right,selfKeyPosition_selfKeyColumn]

theorem cases_column (P : Fin M → Prop) (hp : ∀ i, P (pubAt i))
    (hc : ∀ u v l, P (atDigit (u,v) l)) : ∀ j, P j := by
  intro j
  unfold count errorCount at j
  refine Fin.addCases (fun i ↦ hp i) (fun c ↦ ?_) j
  let a := selfKeyPosition N L c
  have he : selfKeyColumn a.1 a.2.1 a.2.2 = c := by
    simp only [a,selfKeyColumn,selfKeyPosition,Prod.mk.eta,Equiv.apply_symm_apply]
  simpa only [levelRow,he] using! hc a.1 a.2.1 a.2.2

theorem column_inv (j : Fin M) :
    column k π.symm ρ.symm (column k π ρ j) = j := by
  induction j using cases_column k with
  | hp i => rw [column_public,column_public]
  | hc u v l =>
    rw [column_control,column_control,Equiv.symm_apply_apply]
    have h : tagPerm k π.symm = (tagPerm k π).symm := by simp [tagPerm]; rfl
    rw [h,Equiv.symm_apply_apply]

def perm : Equiv.Perm (Fin M) :=
  ⟨column k π ρ,column k π.symm ρ.symm,column_inv k π ρ,column_inv k π.symm ρ.symm⟩

def route (X : Batch k) : Batch k :=
  (fun i j ↦ X.1 (π i) (column k π ρ j),fun j ↦ X.2 (column k π ρ j))

def rewire (v : View k) := save (route k π ρ (readView g (maskingView g v)))

theorem stamp_route (t : Secret k) :
    route k π ρ (stamp g pp t) = stamp g pp (t ∘ ρ) := by
  have hh (j : Fin M) :
      jointMessages g t (column k π ρ j) = jointMessages g (t ∘ ρ) j ∧
      (jointLayout g N pp).coordinate (column k π ρ j) =
        Option.map π ((jointLayout g N pp).coordinate j) ∧
      (jointLayout g N pp).weight (column k π ρ j) = (jointLayout g N pp).weight j := by
    induction j using cases_column k with
    | hp i =>
      rw [column_public]
      simp [jointMessages,jointLayout,publicColumn,errorCount]
    | hc u v l =>
      rw [column_control]
      cases v using Fin.cases <;>
        simp [jointMessages,jointLayout,levelRow,errorCount,tagPerm,selfKeyMessages,
          selfKeyLayout,binaryEmbed]
  apply Prod.ext
  · ext i j
    simp only [route,stamp,maskShift,(hh j).1,(hh j).2.1,(hh j).2.2]
    cases (jointLayout g N pp).coordinate j <;> simp
  funext j
  simp [route,stamp,bodyShift,(hh j).1,(hh j).2.1,(hh j).2.2]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
