import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileTagSIS

/-! # Prediction rates under the two public column transformations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

abbrev Readers := Fin (prime k ^ 2) → Reader k
variable (τ : Tags k) (u : Readers k)

noncomputable def accuracy (s : Secret k) (X : Batch k) :=
  𝔼 a, if someTag k τ u a s X then (1:ℝ) else 0

def Frequent (m : ℕ) (s : Secret k) (X : Batch k) : Prop :=
  1 ≤ (m:ℝ) * accuracy k τ u s X

def Explains (m : ℕ) : Prop :=
  ∀ X, f (save X) = Swap.fallback k ∨ Frequent k τ u m (f (save X)) X

def pullReaders (G : View k → View k) : Readers k := fun i ↦ u i ∘ G

theorem preserve_rate {m : ℕ} (h : Explains k f τ u m)
    (G : View k → View k) (r : Batch k → Batch k)
    (hr : ∀ x z, z j₀ = 0 → G (save (x + (0,z))) = save (r x + (0,z))) :
    Explains k (f ∘ G) τ (pullReaders k u G) m := by
  intro X
  have h0 := hr X 0 rfl
  simp only [Prod.mk_zero_zero,add_zero] at h0
  simp only [Function.comp_apply,h0]
  refine (h (r X)).imp_right ?_
  intro hp
  have eq (a s : Secret k) (i : Idx) :
      G (save (revise k (grid k i) a s X)) = save (revise k (grid k i) a s (r X)) := by
    have hz : residual k (grid k i) a s j₀ = 0 := by
      by_contra hn
      have ht := (support_pair k i a s _ hn).1
      rw [Swap.first,Avoid.touches,Fin.addCases_left] at ht
      contradiction
    have hrev (Y : Batch k) : revise k (grid k i) a s Y = Y + (0,-residual k (grid k i) a s) := by
      exact Prod.ext (add_zero _).symm (sub_eq_add_neg _ _)
    simpa only [hrev]
      using hr X (-residual k (grid k i) a s) (by simp [hz])
  have he (a s : Secret k) : someTag k τ (pullReaders k u G) a s X ↔ someTag k τ u a s (r X) := by
    simp only [someTag,matchesTag,pullReaders,Function.comp_apply,eq]
  simpa only [Frequent,accuracy,he] using hp

def eraseMap (a : Option (Fin N)) : View k → View k :=
  match a with
  | none => id
  | some i => Homogeneous.clear k i

theorem erased (a : Option (Fin N)) : Homogeneous.erase k f a = f ∘ eraseMap k a := by
  cases a <;> rfl

theorem rate_edit {c : ℕ} (h : Explains k f τ u c) (i : Carry.IndexAt k) :
    Explains k (Equation.reverse k f i) τ (pullReaders k u (Carry.edit k (Carry.roll k i))) c := by
  apply preserve_rate k f τ u h (Carry.edit k (Carry.roll k i))
    (fun x ↦ (x.1,Function.update x.2 j₀ (Carry.roll k i (x.2 j₀))))
  intro x z hz
  simp only [Carry.edit,unpack,readView_storeTranscript,Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,
    add_zero,Pi.add_apply,hz]
  apply congrArg (storeTranscript (native k))
  refine Prod.ext rfl ?_
  funext j
  by_cases he : j = j₀ <;> simp [he,hz]

theorem rate_erase {c : ℕ} (h : Explains k f τ u c)
    (a : Option (Fin N)) : Explains k (Homogeneous.erase k f a) τ (pullReaders k u (eraseMap k a)) c := by
  cases a with
  | none => exact h
  | some i =>
    apply preserve_rate k f τ u h (Homogeneous.clear k i)
      (fun x ↦ (x.1 - Kernel.spike k i (x.2 j₀),Function.update x.2 j₀ 0))
    intro x z hz
    simp only [Homogeneous.clear,unpack,readView_storeTranscript,Prod.mk_add_mk,Prod.fst_add,
      Prod.snd_add,add_zero,Pi.add_apply,hz]
    apply congrArg (storeTranscript (native k))
    refine Prod.ext rfl ?_
    funext j
    by_cases he : j = j₀ <;> simp [he,hz]


theorem erase_reads {B : Polynomial ℕ} (a : Option (Fin N)) (i : Idx)
    (hu : Reads k (u i) (B.eval k)) :
    Reads k (pullReaders k u (eraseMap k a) i) ((Homogeneous.Gates.budget B).eval k) := by
  intro l
  let j := grid k i (.inl ⟨0,by unfold depth scale; positivity⟩)
  have hh := Homogeneous.Gates.erase_size k (fun v _ ↦ u i v l) a j (hu l)
  rw [erased] at hh
  exact hh

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
