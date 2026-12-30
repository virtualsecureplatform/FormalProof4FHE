import FormalProof4FHE.LWE.GSWOneCircularStateScanSecurity

/-! # Conditional comparison on adaptively selected mask rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WaveSection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction
open Finset
open Restriction (Masks masks join joined)
open MaskWave
open WaveEnergy
open NativePad (avg_prod)

section

variable {q n m d l w : ℕ} [NeZero q] {I : Type} [Fintype I] [Nonempty I]
local notation "K" => Bits n
local notation "Body" => (Fin m → ZMod q)
local notation "Fn" => BatchTranscript (ZMod q) n m → ℝ
local notation "Shift" => Bits n → (Fin m → ZMod q)
local notation "Part" => Fin d ⊕ Fin l ≃ Fin n
local notation "SlotFn" => BatchTranscript (ZMod q) d m → ℝ
local notation "Out" => Masks q l m
local notation "Inner" => Masks q d m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)

/-! ## Fixing the exterior mask while retaining every response -/

def restrict (e : Part) (B : Out) (F : Fn) : SlotFn :=
  fun X ↦ F (masks e (X.1,B),X.2)

def remap (e : Part) (B : Out) (z : Shift) (v : Bits l) (a : Bits d) : Body :=
  binaryEmbed v ᵥ* B + z (join e Bool (a,v))

omit [NeZero q] in
theorem restrict_emit (e : Part) (B : Out) (z : Shift) (F : Fn)
    (v : Bits l) (a : Bits d) (A : Inner) :
    F (emit z (join e Bool (a,v)) (masks e (A,B))) =
      restrict e B F (emit (remap e B z v) a A) := by
  simp only [restrict,emit,joined,remap,add_assoc]

theorem join_avg (e : Part) (f : K → ℝ) :
    (𝔼 s, f s) = 𝔼 v : Bits l, 𝔼 a : Bits d, f (join e Bool (a,v)) := by
  rw [expect_comm]
  exact (Fintype.expect_equiv (join e Bool) (fun p ↦ f (join e Bool p)) f (fun _ ↦ rfl)).symm.trans
    (avg_prod _)

theorem each (e : Part) (B : Out) (z : Shift) (F : Fn) {ε : ℝ}
    (hf : ∀ y, deviation y (restrict e B F) ≤ ε) :
    (𝔼 s, |(𝔼 A, F (emit z s (masks e (A,B)))) - 𝔼 X, restrict e B F X|) ≤ ε := by
  rw [join_avg e]
  refine expect_le univ_nonempty fun v _ ↦ ?_
  simp only [restrict_emit]
  exact hf (remap e B z v)

/-! ## Choosing the remaining rows from the exterior data -/

/-- A distribution of row restrictions. The row positions and the
fixed exterior values may vary together. Plugging in fresh uniform
rows must give a uniform mask. -/
def Uniform (e : I → Part) (B : I → Out) : Prop :=
  ∀ f : Mask → ℝ, (𝔼 A, f A) = 𝔼 i, 𝔼 A, f (masks (e i) (A,B i))

theorem ordinary (e : Part) :
    Uniform (fun _ : Out ↦ e) (fun B : Out ↦ B) := by
  intro f
  rw [expect_comm]
  exact (Fintype.expect_equiv (masks e) (fun p ↦ f (masks e p)) f (fun _ ↦ rfl)).symm.trans
    (avg_prod _)

omit [Nonempty I] in
theorem Uniform.ideal {e : I → Part} {B : I → Out} (h : Uniform e B) (F : Fn) :
    (𝔼 X, F X) = 𝔼 i, 𝔼 X, restrict (e i) (B i) F X := by
  rw [avg_prod F,h (fun A ↦ 𝔼 y, F (A,y))]
  exact expect_congr rfl fun i _ ↦ (avg_prod (restrict (e i) (B i) F)).symm

omit [Nonempty I] in
theorem Uniform.average {e : I → Part} {B : I → Out} (h : Uniform e B)
    (F : Fn) (z : Shift) (ε : I → ℝ)
    (hf : ∀ i y, deviation y (restrict (e i) (B i) F) ≤ ε i) :
    deviation z F ≤ 𝔼 i, ε i := by
  let a (s : K) (i : I) := 𝔼 A, F (emit z s (masks (e i) (A,B i)))
  let c (i : I) := 𝔼 X, restrict (e i) (B i) F X
  calc
    deviation z F ≤ 𝔼 s, 𝔼 i, |a s i - c i| := by
      refine expect_le_expect fun s _ ↦ ?_
      rw [h (fun A ↦ F (emit z s A)),h.ideal F,← expect_sub_distrib]
      exact abs_expect_le _ _
    _ ≤ _ := by
      rw [expect_comm]
      exact expect_le_expect fun i _ ↦ each (e i) (B i) z F (hf i)

theorem Uniform.bound {e : I → Part} {B : I → Out} (h : Uniform e B)
    (F : Fn) (z : Shift) {ε : ℝ}
    (hf : ∀ i y, deviation y (restrict (e i) (B i) F) ≤ ε) : deviation z F ≤ ε :=
  (h.average F z (fun _ ↦ ε) hf).trans_eq (expect_const univ_nonempty _)

theorem fixed (e : Part) (F : Fn) (z : Shift) {ε : ℝ}
    (hf : ∀ B : Out, ∀ y, deviation y (restrict e B F) ≤ ε) : deviation z F ≤ ε :=
  (ordinary e).bound F z hf

/-! ## Reading exterior rows adaptively with no loss per level -/

/-- A stage can inspect any set of mask rows. The next set and the
terminal test can be different at each child. A more general partition
is allowed when it preserves the uniform mask law. -/
inductive Adaptive (T : ∀ a : ℕ, (BatchTranscript (ZMod q) a m → ℝ) → Prop) :
    ∀ {a : ℕ}, (BatchTranscript (ZMod q) a m → ℝ) → Prop where
  | stop {a : ℕ} {F : BatchTranscript (ZMod q) a m → ℝ} (h : T a F) : Adaptive T F
  | stage {a d l : ℕ} {F : BatchTranscript (ZMod q) a m → ℝ}
      {J : Type} [Fintype J] [Nonempty J]
      {e : J → (Fin d ⊕ Fin l ≃ Fin a)} {B : J → Masks q l m}
      (h : Uniform e B) (children : ∀ i, Adaptive T (restrict (e i) (B i) F)) :
      Adaptive T F

theorem Adaptive.inspect {T : ∀ a : ℕ, (BatchTranscript (ZMod q) a m → ℝ) → Prop}
    {F : Fn} (e : Part) (hc : ∀ B : Out, Adaptive T (restrict e B F)) :
    Adaptive T F :=
  .stage (ordinary e) hc

theorem Adaptive.bound {T : ∀ a : ℕ, (BatchTranscript (ZMod q) a m → ℝ) → Prop}
    {F : Fn} (h : Adaptive T F) {ε : ℝ}
    (ht : ∀ a G, T a G → ∀ y, deviation y G ≤ ε) (z : Shift) :
    deviation z F ≤ ε := by
  induction h with
  | stop hf => exact ht _ _ hf z
  | stage h _ ih => exact h.bound _ z ih

end

end FormalProof4FHE.LWE.GSWOneCircular.WaveSection
