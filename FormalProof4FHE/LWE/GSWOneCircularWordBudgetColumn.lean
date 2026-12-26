import FormalProof4FHE.LWE.GSWOneCircularWordBudgetRate

/-! # From an entire mask column to the selected active positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordBudget
open OracleComp Finset
open WordDither (Local)

section

open WordRectangle (Form)

theorem pull {X Y : Type} {n u : ℕ} {B : ℝ} {f : (Fin n → X) → ℝ} (hf : Form B f)
    (p : (Fin u → Y) → Fin n → X)
    (hp : ∀ i, ∃ (l : Fin u) (v : Y → X), ∀ T, p T i = v (T l)) :
    Form B (fun T ↦ f (p T)) := by
  obtain ⟨I,hI,c,g,hg,hu,hb,ht,he⟩ := hf
  choose j v hv using hp
  let G (a : I) (l : Fin u) (y : Y) := ∏ i with j i = l, g a i (v i y)
  have hprod (a : I) (T : Fin u → Y) : (∏ l, G a l (T l)) = ∏ i, g a i (p T i) := by
    rw [← Finset.prod_fiberwise univ j (fun i ↦ g a i (p T i))]
    refine Finset.prod_congr rfl fun l _ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hv,(Finset.mem_filter.mp hi).2]
  refine ⟨I,hI,c,G,fun _ _ _ ↦ prod_nonneg fun _ _ ↦ hg _ _ _,
    fun _ _ _ ↦ prod_le_one₀ (fun _ _ ↦ hg _ _ _) (fun _ _ ↦ hu _ _ _),hb,?_,?_⟩
  · intro T
    simp only [hprod]
    exact ht _
  intro T
  simp only [hprod]
  exact he _

end

section

variable {n m u q b : ℕ}
local notation "Q" => ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
local notation "Rows" => Fin u → ZMod q
open WordRectangle (Form)
open NativeWord (column vector)
open WordDither (addWords)
open NativeParity (accept)

def fill (j : Fin m) (X : Raw) (v : Fin n → Q) : Raw :=
  ((fun i c ↦ if j = c then v i else X.1 i c),X.2)

def Split (b : ℕ) (j : Fin m) (f : Test) :=
  ∀ X, Form (2^b) (fun v ↦ accept f (fill j X v))

theorem fill_eq (j : Fin m) (e : Sel) (X : Raw) (T : Rows) :
    fill j X (fun i ↦ (addWords j e X T).1 i j) = addWords j e X T := by
  apply Prod.ext
  · ext i c
    by_cases hc : j = c
    · subst c
      simp [fill]
    simp [fill,addWords,Matrix.add_apply,column,hc]
  simp [fill,addWords]

theorem local_word (hu : 0 < u) (j : Fin m) (e : Sel) (X : Raw) (i : Fin n) :
    ∃ (l : Fin u) (v : Q → Q), ∀ T, (addWords j e X T).1 i j = v (T l) := by
  by_cases h : ∃ l, e l = i
  · obtain ⟨l,rfl⟩ := h
    refine ⟨l,fun y ↦ X.1 (e l) j + y,fun T ↦ ?_⟩
    simp only [addWords,Prod.fst_add,Matrix.add_apply,column,ite_true,vector,Finset.sum_apply]
    rw [Finset.sum_eq_single l]
    · rw [Pi.single_eq_same]
    · exact fun a _ ha ↦ Pi.single_eq_of_ne (fun hh ↦ ha (e.injective hh.symm)) _
    simp
  refine ⟨⟨0,hu⟩,fun _ ↦ X.1 i j,fun T ↦ ?_⟩
  simp only [addWords,Prod.fst_add,Matrix.add_apply,column,ite_true,vector,Finset.sum_apply]
  rw [Finset.sum_eq_zero (fun l _ ↦ Pi.single_eq_of_ne (fun hh ↦ h ⟨l,hh.symm⟩) _),add_zero]

theorem Split.local_form {j : Fin m} {f : Test} (h : Split b j f) (hu : 0 < u)
    (e : Sel) : Local b j e f := by
  intro X
  have he := pull (h X) (fun T i ↦ (addWords j e X T).1 i j) (local_word hu j e X)
  simpa only [fill_eq] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.WordBudget
