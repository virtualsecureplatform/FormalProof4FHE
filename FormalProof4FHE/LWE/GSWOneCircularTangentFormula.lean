import FormalProof4FHE.LWE.GSWOneCircularTangentFairCombined

/-! # Modular arithmetic formulas for the shared-vector reduction

Inputs are individual residues and recycling bits. The circuit layout
and constants can depend on public parameters only. Size counts binary
ring operations in formula trees, even when a subexpression is reused.
-/

open Matrix OracleComp
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Formula
open Recycle Restriction GSWSampling GSWTranscriptCompiler GSWQuadraticPreimageGSW

structure Input (q d m : ℕ) where
  raw : BatchTranscript (ZMod q) d (d.choose 2)
  z : Vec q d
  coins : Coins (d.choose 2) m
  error : Vec q m

inductive Expr (q d m : ℕ) where
  | const (x : ZMod q)
  | mask (i : Fin d) (j : Triangle.Index d)
  | body (j : Triangle.Index d)
  | coord (i : Fin d)
  | flag (j : Fin m) (u : Triangle.Index d)
  | noise (j : Fin m)
  | add (x y : Expr q d m)
  | sub (x y : Expr q d m)
  | mul (x y : Expr q d m)

variable {q d m : ℕ}

def Expr.eval (x : Input q d m) : Expr q d m → ZMod q
  | .const c => c
  | .mask i j => x.raw.1 i j
  | .body j => x.raw.2 j
  | .coord i => x.z i
  | .flag j u => if x.coins j u then 1 else 0
  | .noise j => x.error j
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x

def Expr.size : Expr q d m → ℕ
  | .add a b | .sub a b | .mul a b => a.size + b.size + 1
  | _ => 0

def Fits (b : ℕ) (F : Input q d m → ZMod q) :=
  ∃ e : Expr q d m, e.size ≤ b ∧ ∀ x, e.eval x = F x

namespace Fits
variable {b c : ℕ} {F G : Input q d m → ZMod q}

theorem bigger (h : Fits b F) (hb : b ≤ c) : Fits c F :=
  let ⟨e,he,hf⟩ := h
  ⟨e,he.trans hb,hf⟩

theorem constant (y : ZMod q) : Fits (d := d) (m := m) b (fun _ ↦ y) :=
  ⟨.const y, Nat.zero_le _, fun _ ↦ rfl⟩

theorem add (hf : Fits b F) (hg : Fits c G) : Fits (b+c+1) (fun x ↦ F x + G x) := by
  obtain ⟨e,he,hf⟩ := hf
  obtain ⟨g,hg,hh⟩ := hg
  exact ⟨.add e g, Nat.succ_le_succ (Nat.add_le_add he hg), fun x ↦ by simp [Expr.eval,hf,hh]⟩

theorem sub (hf : Fits b F) (hg : Fits c G) : Fits (b+c+1) (fun x ↦ F x - G x) := by
  obtain ⟨e,he,hf⟩ := hf
  obtain ⟨g,hg,hh⟩ := hg
  exact ⟨.sub e g, Nat.succ_le_succ (Nat.add_le_add he hg), fun x ↦ by simp [Expr.eval,hf,hh]⟩

theorem mul (hf : Fits b F) (hg : Fits c G) : Fits (b+c+1) (fun x ↦ F x * G x) := by
  obtain ⟨e,he,hf⟩ := hf
  obtain ⟨g,hg,hh⟩ := hg
  exact ⟨.mul e g, Nat.succ_le_succ (Nat.add_le_add he hg), fun x ↦ by simp [Expr.eval,hf,hh]⟩

theorem scale (a : ZMod q) (hf : Fits b F) : Fits (b+1) (fun x ↦ a * F x) := by
  simpa only [zero_add] using (constant (b := 0) a).mul hf

theorem sum {α : Type} (s : Finset α) (H : α → Input q d m → ZMod q)
    (h : ∀ i, Fits b (H i)) : Fits (s.card*(b+1)) (fun x ↦ ∑ i ∈ s, H i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact constant _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    exact ((h a).add ih).bigger (by rw [Nat.succ_mul]; omega)

end Fits

local notation "N" => Nat.choose d 2

def translated (a : ℕ) (x : Input q d m) : BatchTranscript (ZMod q) d N :=
  (x.raw.1 + slope a x.z, x.raw.2 + outer a x.z)

variable (a : ℕ)

theorem mask (i : Fin d) (c : Triangle.Index d) :
    Fits 2 (fun x : Input q d m ↦ (translated a x).1 i c) := by
  obtain ⟨u,v,h,rfl⟩ := Triangle.covers c
  let j := Triangle.rank u v h
  by_cases hu : i = u
  · refine ⟨.sub (.mask i j) (.mul (.const (2^a)) (.coord v)), le_rfl, fun x ↦ ?_⟩
    simp [Expr.eval, translated, slope, Half.pair_rank, hu, h.ne, j, sub_eq_add_neg]
  by_cases hv : i = v
  · refine ⟨.sub (.mask i j) (.mul (.const (2^a)) (.coord u)), le_rfl, fun x ↦ ?_⟩
    simp [Expr.eval, translated, slope, Half.pair_rank, hv, h.ne', j, sub_eq_add_neg]
  refine ⟨.mask i j, Nat.zero_le _, fun x ↦ ?_⟩
  simp [Expr.eval, translated, slope, Half.pair_rank, hu, hv, j]

theorem body (c : Triangle.Index d) :
    Fits 3 (fun x : Input q d m ↦ (translated a x).2 c) := by
  obtain ⟨u,v,h,rfl⟩ := Triangle.covers c
  refine ⟨.add (.body (Triangle.rank u v h)) (.mul (.mul (.const (2^a)) (.coord u)) (.coord v)), le_rfl, ?_⟩
  intro x
  simp [Expr.eval, translated, outer, Half.pair_rank]

theorem mixed (j : Fin m) (F : Triangle.Index d → Input q d m → ZMod q)
    (hf : ∀ u, Fits 3 (F u)) :
    Fits (N*5) (fun x ↦ ∑ u, if x.coins j u then F u x else 0) := by
  have he (u : Triangle.Index d) :
      Fits 4 (fun x : Input q d m ↦ if x.coins j u then F u x else 0) := by
    have hc : Fits 0 (fun x : Input q d m ↦ if x.coins j u then 1 else 0) :=
      ⟨.flag j u,le_rfl,fun _ ↦ rfl⟩
    simpa only [ite_mul, one_mul, zero_mul] using hc.mul (hf u)
  simpa only [Finset.card_univ, Triangle.Index, Fintype.card_fin] using
    Fits.sum Finset.univ _ he

theorem recycle_mask (i : Fin d) (j : Fin m) :
    Fits (N*5) (fun x : Input q d m ↦ (recycle (translated a x) x.coins).1 i j) := by
  have he := mixed (q := q) j (fun u x ↦ (translated a x).1 i u)
    (fun u ↦ (mask a i u).bigger (by decide))
  change Fits _ (fun x : Input q d m ↦ (∑ u, if x.coins j u then
    (fun v ↦ (translated a x).1 v u) else (0 : Vec q d)) i)
  simp only [Finset.sum_apply, ite_apply, Pi.zero_apply]
  exact he

theorem recycle_body (j : Fin m) :
    Fits (N*5) (fun x : Input q d m ↦ (recycle (translated a x) x.coins).2 j) :=
  mixed j (fun u x ↦ (translated a x).2 u) (body a)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Formula
