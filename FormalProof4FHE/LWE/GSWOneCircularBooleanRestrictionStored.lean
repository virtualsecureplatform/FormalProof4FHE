import FormalProof4FHE.LWE.GSWOneCircularBooleanRestrictionRates

/-! # One-circular security for randomized AC⁰ observers on stored keys -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
open Prediction

section

open OracleComp
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
variable {n m d B : ℕ} {X : Type} {S : Signals X}

theorem or_bank {a : ℕ} (f : Fin a → X → Bool) (hf : ∀ j, Builds S {f j} B) :
    Builds S {fun x ↦ decide (∃ j, f j x = true)} (a * (B+1)) := by
  have aux (s : Finset (Fin a)) :
      Builds S {fun x ↦ decide (∃ j ∈ s, f j x = true)} (s.card * (B+1)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, false_and,exists_false,decide_false,
        Finset.card_empty,zero_mul]
      exact .constant _ _
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul,← add_assoc]
      convert Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine ih (hf i) (· || ·) using 1
      congr 1
      funext x
      apply Bool.eq_iff_iff.mpr
      simp
      exact or_comm
  simpa using aux Finset.univ

def gates (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => m * (gates m d + 1) + 1

noncomputable def gateBound (P : Polynomial ℕ) : ℕ → Polynomial ℕ
  | 0 => 1
  | d+1 => P * (gateBound P d + 1) + 1

theorem gate_eval (P : Polynomial ℕ) (k d : ℕ) :
    (gateBound P d).eval k = gates (P.eval k) d := by
  induction d with
  | zero => simp [gateBound,gates]
  | succ d ih => simp [gateBound,gates,ih]

theorem gates_pos (m d : ℕ) : 1 ≤ gates m d := by
  cases d <;> simp [gates]

theorem Formula.builds {f : Bits n → Bool} (h : Formula m d f) (e : X → Bits n)
    (he : ∀ i, (fun x ↦ e x i) ∈ S) (a : Bool → Bool) :
    Builds S {fun x ↦ a (f (e x))} (gates m d) := by
  induction h generalizing a with
  | @input d f hl =>
    apply Builds.budget _ (gates_pos m d)
    cases hl with
    | const => exact Builds.budget (.constant _ _) (by decide)
    | bit i b => exact .gate (he i) (he i) (fun v _ ↦ a (b v))
  | neg _ ih => exact ih (fun b ↦ a (!b))
  | @any d u hu f _ ih =>
    have hb := or_bank (fun i x ↦ f i (e x)) (fun i ↦ ih i id)
    refine Builds.budget (Builds.series hb
      (Builds.gate (Set.mem_singleton _) (Set.mem_singleton _) (fun b _ ↦ a b))) ?_
    rw [gates]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _

/-- The observer reads the given wires. Each coin fixing has d layers
of Boolean gates with fan-in at most m, with negations allowed. -/
def Observer (S : Signals X) (m d : ℕ) (D : X → ProbComp Bool) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (n : ℕ)
      (e : X → Bits n) (f : I → Bits n → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ j, (fun x ↦ e x j) ∈ S) ∧
    (∀ i, Formula m d (f i)) ∧
    ∀ x, Sketch.accept (D x) = ∑ i, p i * bitValue (f i (e x))

theorem Observer.mixture {D : X → ProbComp Bool} (h : Observer S m d D) :
    Mixture S D (gates m d) := by
  obtain ⟨I,hI,p,n,e,f,hp,ht,he,hf,ha⟩ := h
  refine ⟨I,hI,p,fun i x ↦ f i (e x),hp,ht,fun i ↦ (hf i).builds e he id,?_⟩
  intro x
  rw [ha]
  apply Finset.sum_congr rfl
  intro i _
  cases h : f i (e x) <;> simp [Sketch.accept,bitValue,h]

theorem Observer.average {D : X → ProbComp Bool} (h : Observer S m d D) (Y : Bits n → X)
    (hy : ∀ g ∈ S, Literal (g ∘ Y)) :
    Average m d (fun s ↦ Sketch.accept (D (Y s))) := by
  obtain ⟨I,hI,p,u,e,f,hp,ht,he,hf,ha⟩ := h
  have hw : Wiring (e ∘ Y) := fun j ↦ hy _ (he j)
  exact ⟨I,hI,p,fun i ↦ f i ∘ e ∘ Y,hp,ht,fun i ↦ (hf i).pull hw,fun s ↦ ha (Y s)⟩

end

/-! ## Security for bounded-depth observers on the actual stored key -/

section

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open StoredParity.Circuit StoredParity.Circuit.Correction StoredParity.Circuit.Correction.Worst.Padding
open GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot grows index_negligible)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeSlice (freeCount)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeBias (orbitBits pattern)
open NativeProtocol (undo)
open Tangent.Clique.Direct.Complement (publicMap flag indicator negateRows flipRaw)
variable {q n w : ℕ} [NeZero q] (a : GSWGadget.Parameters q) (p : ℕ)
local notation "cols" => errorCount a n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount a n p)

omit [NeZero q] in
theorem unary (f : Bits n → Bool) (j : Fin n) (h : ∀ s t : Bits n, s j = t j → f s = f t) :
    Literal f := by
  have he : f = fun x ↦ f (fun _ ↦ x j) := funext fun x ↦ h x _ rfl
  rw [he]
  exact .bit j (fun b ↦ f (fun _ ↦ b))

theorem one_column (X : Raw) (j : Option (Fin n)) (b : Fin w) (c : Fin cols) :
    Literal (fun s ↦ bit (j,c,b) (flipRaw a p (pattern s) X)) := by
  let F := fun c (s : Bits n) ↦ bit (j,c,b) (flipRaw a p (pattern s) X)
  have he (c : Fin cols) (s t : Bits n)
      (hf : flag a p (pattern s) c = flag a p (pattern t) c)
      (hm : jointMessages a (p := p) (indicator (pattern s)) c =
        jointMessages a (p := p) (indicator (pattern t)) c) : F c s = F c t := by
    cases j with
    | none => simp [F,bit,flipRaw,negateRows,stamp,bodyShift,hf,hm]
    | some r =>
      let cell := fun z : Bits n ↦
        Tangent.Clique.Direct.Flip.reflect (flag a p (pattern z) c) (X.1 r c) +
          (stamp a p (indicator (pattern z))).1 r c
      have hc : cell s = cell t := by simp [cell,stamp,maskShift,hf,hm]
      exact congrArg (fun y ↦ (word w y).getLsbD b) hc
  change Literal (F c)
  refine Fin.addCases (m := p) (n := n * ((n+1)*a.levels)) (fun i ↦ ?_) (fun l ↦ ?_) c
  · let b₀ := F (Fin.castAdd _ i) (fun _ ↦ false)
    have hc : F (Fin.castAdd _ i) = fun _ ↦ b₀ := by
      funext s
      exact he _ s _ (by simp [Tangent.Clique.Direct.Complement.flag]) (by simp [jointMessages])
    rw [hc]
    exact .const _
  · apply unary _ (selfKeyPosition n a.levels l).1
    intro s t h
    apply he
    · simp [Tangent.Clique.Direct.Complement.flag,pattern,h]
    · simp [jointMessages,selfKeyMessages,binaryEmbed,indicator,pattern,h]

theorem stored_literal (X : Raw) (f : StoredView a n p → Bool) (hf : f ∈ stored a p n w) :
    Literal (f ∘ fun s ↦ publicMap a p (pattern s) (storeTranscript a X)) := by
  obtain ⟨_,⟨⟨j,c,b⟩,rfl⟩,rfl⟩ := hf
  simp only [Function.comp_def,publicMap,readView_storeTranscript]
  exact one_column a p X j b c

variable (k : ℕ) {m d : ℕ}
local notation "S" => StoredParity.Circuit.wires k

theorem bounded_undo {D : ViewObserver k} (h : Observer S m d D) :
    Bounded k d m (undo k D) := by
  intro X
  exact h.average
    (fun s ↦ publicMap (native k) (publicSamples k) (pattern s) (storeTranscript (native k) X))
    (stored_literal (native k) (publicSamples k) X)

def AC0 (D : ∀ i, ViewObserver i) :=
  ∃ (d : ℕ) (P : Polynomial ℕ), ∀ i, Observer (StoredParity.Circuit.wires i) (P.eval i) d (D i)

theorem ac0_original (hl : Hard dimension) (D : ∀ i, ViewObserver i) (h : AC0 D) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨d,P,hP⟩ := h
  have hs : Small D (gateBound P d) := by
    intro i
    rw [gate_eval]
    exact (hP i).mixture
  exact bounded_original hl _ D hs d P (Eventually.of_forall fun i ↦ bounded_undo i (hP i))

end

end FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
