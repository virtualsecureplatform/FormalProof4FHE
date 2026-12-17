import FormalProof4FHE.LWE.GSWOneCircularStoredParityKernel

/-! # Removing the right-hand side of the exact equation -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Homogeneous
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k

open Digits.Carry (block pos hint)
local notation "W" => block k
local notation "T" => ZMod (2^k)
local notation "U" => Fin N → T

open Digits.Kernel (spike pack remove)
open IntervalCover.Circuit.Gates.Decode (unpack)
local notation "read" => unpack (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "avg" => Conditional.mean k
local notation "I" => Option (Fin N)

noncomputable def pick (s : Secret k) : I :=
  if h : ∃ i, s i = true then some h.choose else none

noncomputable def project (s : Secret k) (A : AType) : AType :=
  match pick k s with
  | none => A
  | some i => remove k s i A

theorem empty (s : Secret k) (h : pick k s = none) (A : AType) : hint k s A = 0 := by
  have hh (i : Fin N) : s i = false := by
    by_contra! hi
    have ht : ∃ i, s i = true := ⟨i,by simpa using hi⟩
    simp [pick,ht] at h
  simp [hint,Carry.total,hh]

theorem chosen (s : Secret k) {i : Fin N} (h : pick k s = some i) : s i = true := by
  unfold pick at h
  split at h
  · rename_i ht
    rw [← Option.some.inj h]
    exact ht.choose_spec
  contradiction

def insertRow (i : Fin N) (b : R) (v : View k) :=
  save (read v + (spike k i b,Pi.single j₀ b))

def clear (i : Fin N) (v : View k) :=
  let a := read v
  save (a.1 - spike k i (a.2 j₀),Function.update a.2 j₀ 0)

theorem inserted (i : Fin N) (v : View k) (A : AType) (b : R) :
    insertRow k i b (Exterior.patch k v A 0) =
      Exterior.patch k v (A + spike k i b) b := by
  simp only [insertRow,Exterior.patch,unpack,readView_storeTranscript,Prod.mk_add_mk]
  apply congrArg (storeTranscript (native k))
  apply Prod.ext
  · ext l j
    by_cases h : j = j₀ <;>
      simp [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Local.splice,
        spike,h]
  funext j
  by_cases h : j = j₀
  · subst j; simp
  simp [h]

theorem cleared (i : Fin N) (v : View k) (A : AType) (b : R) :
    clear k i (Exterior.patch k v A b) =
      Exterior.patch k v (A - spike k i b) 0 := by
  simp only [clear,Exterior.patch,unpack,readView_storeTranscript,Function.update_self,
    Function.update_idem]
  apply congrArg (storeTranscript (native k))
  refine Prod.ext ?_ rfl
  ext l j
  by_cases h : j = j₀ <;>
    simp [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Local.splice,
      spike,h]

variable (f : Guess k)

def fill (a : I) (b : T) : Guess k :=
  match a with
  | none => f
  | some i => f ∘ insertRow k i (pack k b)

def erase (a : I) : Guess k :=
  match a with
  | none => f
  | some i => f ∘ clear k i

noncomputable def trial (s : Secret k) (x : Batch k) :=
  𝔼 A, Equation.point k f s x (project k s A) 0

noncomputable def exactTrial (s : Secret k) (x : Batch k) :=
  𝔼 A, Equation.point k f s x A (hint k s A)

noncomputable def success := 𝔼 s, avg (trial k f s)

theorem erased (s : Secret k) (x : Batch k) :
    trial k f s x = exactTrial k (erase k f (pick k s)) s x := by
  cases h : pick k s with
  | none => simp only [trial,exactTrial,erase,empty k s h,project,h]
  | some i =>
    simp only [trial,exactTrial,erase,Equation.point,Function.comp_apply,cleared,project,h,remove]

theorem filled (s : Secret k) (x : Batch k) :
    exactTrial k f s x = 𝔼 b, trial k (fill k f (pick k s) b) s x := by
  cases h : pick k s with
  | none =>
    simp only [trial,exactTrial,fill,empty k s h,project,h,Finset.expect_const Finset.univ_nonempty]
  | some i =>
    have he := Kernel.restore k s (chosen k s h)
      (fun A b ↦ Equation.point k f s x A (pack k b))
    simp only [trial,exactTrial,fill,project,h,Kernel.encode]
    refine he.trans ?_
    simp only [Equation.point,Function.comp_apply,inserted]

theorem select {J : Type} [Fintype J] [Nonempty J]
    (g : I → J → Secret k → Batch k → ℝ) (hn : ∀ a b s x, 0 ≤ g a b s x) :
    ∃ a b, (𝔼 s, avg (fun x ↦ 𝔼 y, g (pick k s) y s x)) ≤
      (N + 1 : ℝ) * 𝔼 s, avg (g a b s) := by
  let h := fun z : I × J ↦ 𝔼 s, avg (g z.1 z.2 s)
  obtain ⟨⟨a,b⟩,_,hm⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  refine ⟨a,b,?_⟩
  calc
    _ ≤ 𝔼 s, avg (fun x ↦ ∑ i, 𝔼 y, g i y s x) := by
      exact Finset.expect_le_expect fun s _ ↦ Trace.mono k fun x ↦
        Finset.single_le_sum (f := fun i ↦ 𝔼 y, g i y s x)
          (fun i _ ↦ Finset.expect_nonneg fun y _ ↦ hn i y s x) (Finset.mem_univ _)
    _ = ∑ i, 𝔼 y, h (i,y) := by
      simp only [Equation.distribute,Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold h
      rw [Finset.expect_comm]
      simp only [Conditional.mean,← Finset.mul_expect,Finset.expect_sum_comm]
    _ ≤ ∑ _ : I, h (a,b) := Finset.sum_le_sum fun i _ ↦
      Finset.expect_le Finset.univ_nonempty fun y _ ↦ hm (i,y) (Finset.mem_univ _)
    _ = _ := by simp [h]

theorem forward :
    ∃ a b, Equation.success k f ≤ (N + 1 : ℝ) * success k (fill k f a b) := by
  have h := select k (fun a b ↦ trial k (fill k f a b))
    (fun _ _ _ _ ↦ Finset.expect_nonneg fun _ _ ↦ Equation.nonneg _ _ _ _ _ _)
  simp_rw [← filled] at h
  exact h

theorem backward :
    ∃ a, success k f ≤ (N + 1 : ℝ) * Equation.success k (erase k f a) := by
  have h := select k (fun a (_ : Unit) ↦ exactTrial k (erase k f a))
    (fun _ _ _ _ ↦ Finset.expect_nonneg fun _ _ ↦ Equation.nonneg _ _ _ _ _ _)
  simp only [Finset.expect_const Finset.univ_nonempty,← erased] at h
  obtain ⟨a,_,ha⟩ := h
  exact ⟨a,ha⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Homogeneous
