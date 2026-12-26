import FormalProof4FHE.LWE.GSWOneCircularDigitBlockSecurity

/-! # Simulating charged questions with unrestricted internal memory -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitProbe
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open NativeSparse (Tree Random)
open DigitSlice (Observers Noises Secure maskAt)
open IntervalBits (out)
open NativeFixedBody (patch)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW
open NativeHints (address address_pair address_public address_body)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open DigitSlice (Flat face Relevant Needed ActiveBudget coefficient residual)
open DigitOwner (AtRow table)
open DigitStream (Machine Run visit finish nextState simulate send sendRight leftState
  columns changeMask localColumn)

/-! ## Charging only requests and replies for an adaptive query -/

section

variable {X Y S C U : Type} {a b v : ℕ}
variable (D : Machine C U S) (c : C)

/-- One access to c sends a bits to a function of that column and
returns b bits. The querying state may be arbitrarily large. -/
def Link (a b : ℕ) :=
  ∃ (request : S → Bits a) (reply : Bits a → U → Bits b) (resume : S → Bits b → S),
    ∀ s u, D.ask s = some c → D.update s u = resume s (reply (request s) u)

variable [DecidableEq C]

theorem step {a b : ℕ} (h : Link D c a b) :
    ∃ (request : S → Bits a) (reply : Bits a → U → Bits b) (resume : S → Bits b → S),
      ∀ s u, nextState D c s u = resume s (reply (request s) u) := by
  obtain ⟨req,rep,g,he⟩ := h
  refine ⟨req,rep,fun s y ↦ if D.ask s = some c then g s y else s,?_⟩
  intro s u
  simp only [nextState]
  split
  · exact he _ _ ‹_›
  · rfl

theorem protocol (h : Link D c a b) (B : X → C → U) (u : Y → U) (v : ℕ) (s : X → S) :
    Tree 1 (v*(b+a)) (fun x y ↦ simulate D c (B x) (u y) v (s x)) := by
  induction v generalizing s with
  | zero =>
    let p := fun x ↦ DigitStream.finish D c (visit D c (B x) (s x))
    have hp (x) : |p x| ≤ 1 := by
      unfold p DigitStream.finish
      split
      · norm_num
      · exact D.unit _
    simpa only [simulate,p,mul_one] using
      (NativeSparse.Tree.leaf (a := 1) (b := 0*(b+a)) p (fun _ : Y ↦ 1) hp (by simp))
  | succ v ih =>
    obtain ⟨req,rep,g,he⟩ := step D c h
    let t := fun x ↦ visit D c (B x) (s x)
    rw [Nat.succ_mul,← Nat.add_assoc]
    simp only [simulate,he]
    refine send (fun x ↦ req (t x))
      (fun i x y ↦ simulate D c (B x) (u y) v (g (t x) (rep i (u y)))) ?_
    intro i
    exact sendRight (fun y ↦ rep i (u y))
      (fun j x y ↦ simulate D c (B x) (u y) v (g (t x) j)) (fun j ↦ ih (fun x ↦ g (t x) j))

theorem shared {I : Type} [Fintype I] [Nonempty I] {d : ℕ}
    (hi : Fintype.card I ≤ 2^d) (msg : X → I) (h : Link D c a b)
    (A : X → Y → C → U) (B : X → C → U) (R : I → Y → U)
    (hB : ∀ x y i, i ≠ c → A x y i = B x i) (hR : ∀ x y, A x y c = R (msg x) y)
    (s : X → S) (F : X → Y → ℝ) (hF : ∀ x y, ∃ L, Run D (A x y) (s x) L (F x y) ∧
      (F x y ≠ 0 → L.count c ≤ v)) :
    Tree 1 (v*(b+a)+d) F := by
  have he : F = fun x y ↦ simulate D c (B x) (R (msg x) y) v (s x) := by
    funext x y
    obtain ⟨L,hl,ht⟩ := hF x y
    rw [← hR x y,DigitStream.accurate D c (hB x y) hl v]
    by_cases hf : F x y = 0
    · simp [hf]
    rw [ite_eq_left (ht hf)]
  rw [he]
  exact leftState hi msg (fun i x y ↦ simulate D c (B x) (R i y) v (s x))
    (fun i ↦ protocol D c h B (R i) v s)

theorem direct (h : Link D c a b) (A : X → Y → C → U) (B : X → C → U) (R : Y → U)
    (hB : ∀ x y i, i ≠ c → A x y i = B x i) (hR : ∀ x y, A x y c = R y)
    (s : X → S) (F : X → Y → ℝ) (hF : ∀ x y, ∃ L, Run D (A x y) (s x) L (F x y) ∧
      (F x y ≠ 0 → L.count c ≤ v)) :
    Tree 1 (v*(b+a)) F :=
  shared D c (show Fintype.card Unit ≤ 2^0 by simp) (fun _ ↦ ()) h A B (fun _ ↦ R) hB hR s F hF

end

/-! ## Randomization and the choice of private data -/

section

variable {X Y Z : Type} {b : ℕ}

theorem shift {F : X → Y → ℝ} (h : Tree 1 b F) (d : ℕ) : Tree 1 (b+d) F := by
  induction h with
  | leaf p q hp hq => exact .leaf p q hp hq
  | left t _ _ hu hv =>
    rw [Nat.add_right_comm]
    exact .left t hu hv
  | right t _ _ hu hv =>
    rw [Nat.add_right_comm]
    exact .right t hu hv

theorem enlarge {F : X → Y → ℝ} (h : Tree 1 b F) {d : ℕ} (hd : b ≤ d) :
    Tree 1 d F := by
  simpa only [Nat.add_sub_of_le hd] using shift h (d-b)

def Ensemble (P : (Z → ℝ) → Prop) (F : Z → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (G : I → Z → ℝ),
    (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧ (∀ r, P (G r)) ∧
    ∀ z, F z = ∑ r, p r * G r z

theorem pure_score {P : (Z → ℝ) → Prop} {F : Z → ℝ} (h : P F) : Ensemble P F :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ F,by simp,by simp,fun _ ↦ h,by simp⟩

theorem compose {P : (Z → ℝ) → Prop} {F : Z → ℝ} (h : Ensemble P F) (φ : X → Y → Z)
    (hc : ∀ G, P G → Tree 1 b (fun x y ↦ G (φ x y))) :
    NativeSparse.Random 1 b (fun x y ↦ F (φ x y)) := by
  obtain ⟨I,hI,p,G,hp,hs,ht,he⟩ := h
  exact ⟨I,hI,p,fun i x y ↦ G i (φ x y),hp,hs,fun i ↦ hc _ (ht i),fun _ _ ↦ he _⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitProbe
