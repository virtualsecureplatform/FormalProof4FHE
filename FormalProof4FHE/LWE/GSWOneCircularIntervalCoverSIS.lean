import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverLowFamily

/-! # The structured inhomogeneous SIS equation in the four-call reduction -/

open scoped Classical BigOperators FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid.Structured
open Third Tensor.Frame

variable {q n r : ℕ}
abbrev Idx (m : ℕ) := Fin m × Fin m
abbrev Mat (q n r : ℕ) := Matrix (Fin n) (Fin r) (ZMod q)

def tensor (A : Mat q n r) : Matrix (Idx n) (Idx r) (ZMod q) :=
  Matrix.of fun i t ↦ A i.1 t.1 * A i.2 t.2

def syndrome (x y : Fin n → ZMod q) : Idx n → ZMod q :=
  fun i ↦ x i.1 * y i.2

def ISIS {I J : Type} [Fintype J] (K : Matrix I J (ZMod q)) (u : I → ZMod q)
    (B : ℕ) (z : J → ℤ) : Prop :=
  (∀ t, (z t).natAbs ≤ B) ∧ K.mulVec (fun t ↦ (z t : ZMod q)) = u

def SIS {I J : Type} [Fintype J] (K : Matrix I J (ZMod q)) (B : ℕ) (z : J → ℤ) : Prop :=
  z ≠ 0 ∧ ISIS K 0 B z

section General
variable {I J : Type} [Fintype J] (K : Matrix I J (ZMod q)) (u : I → ZMod q)

def append : Matrix I (Option J) (ZMod q) :=
  Matrix.of fun i t ↦ t.elim (u i) (K i)

def pin (z : J → ℤ) : Option J → ℤ := fun t ↦ t.elim (-1) z

theorem pinned (B : ℕ) (hB : 1 ≤ B) (z : J → ℤ) :
    ISIS K u B z ↔ SIS (append K u) B (pin z) := by
  have hn : pin z ≠ 0 := by
    intro he
    have h := congrFun he none
    simp [pin] at h
  have hb : (∀ t, (pin z t).natAbs ≤ B) ↔ ∀ t, (z t).natAbs ≤ B := by
    constructor
    · exact fun h j ↦ h (some j)
    · rintro h (_|j)
      · simpa [pin] using hB
      · exact h j
  have he (i : I) : (append K u).mulVec (fun t ↦ (pin z t : ZMod q)) i =
      -u i + K.mulVec (fun t ↦ (z t : ZMod q)) i := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_option,append,pin]
  rw [SIS,and_iff_right hn]
  simp only [ISIS,hb,funext_iff,he,Pi.zero_apply,neg_add_eq_zero]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ eq_comm

theorem normalized (B : ℕ) (hB : 1 ≤ B) :
    (∃ z, ISIS K u B z) ↔ ∃ v, SIS (append K u) B v ∧ v none = -1 := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨pin z,(pinned K u B hB z).mp hz,rfl⟩
  · rintro ⟨v,hv,h⟩
    have he : pin (fun t ↦ v (some t)) = v := by
      funext t
      cases t
      · exact h.symm
      · rfl
    exact ⟨_,(pinned K u B hB (fun t ↦ v (some t))).mpr (he.symm ▸ hv)⟩

end General

theorem solves_iff (F : Grid.Algorithm q n r) (A : Mat q n r) (x y : Fin n → ZMod q) (B : ℕ) :
    solves F B (A,x,y) ↔ ISIS (tensor A) (syndrome x y) B (F A x y) := by
  have he (z : Coeff r) (i : Idx n) :
      (tensor A).mulVec (fun t ↦ (z t : ZMod q)) i =
        phi A (fun t ↦ z t) i.1 i.2 := by
    unfold Matrix.mulVec dotProduct phi
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [solves, ISIS, funext_iff, he, syndrome, Idx, Prod.forall]

theorem swap (A : Mat q n r) (i : Idx n) (t : Idx r) :
    tensor A i.swap t.swap = tensor A i t := mul_comm _ _

theorem minors (x y : Fin n → ZMod q) (i j k l : Fin n) :
    syndrome x y (i,j) * syndrome x y (k,l) =
      syndrome x y (i,l) * syndrome x y (k,j) := by
  simp only [syndrome]
  ring

theorem proper_matrix [Nontrivial (ZMod q)] (i j : Fin n) (hij : i ≠ j) (a : Fin r) :
    ¬Function.Surjective (tensor (q := q) (n := n) (r := r)) := by
  intro h
  obtain ⟨A,hA⟩ := h (Matrix.of fun p _ ↦ if p.1 = i then 1 else 0)
  have he := swap A (i,j) (a,a)
  simp [hA,Ne.symm hij] at he

theorem proper_target [Nontrivial (ZMod q)] (i j : Fin n) (hij : i ≠ j) :
    ¬Function.Surjective (fun z : (Fin n → ZMod q) × (Fin n → ZMod q) ↦
      syndrome z.1 z.2) := by
  intro h
  obtain ⟨⟨x,y⟩,hxy⟩ := h (fun p ↦ if p.1 = p.2 then 1 else 0)
  have he := minors x y i i j j
  change syndrome x y = _ at hxy
  simp [hxy,hij] at he

open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Security (ViewObserver)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small)
open Low (Routine Col)

variable (P B : Polynomial ℕ) (F : Routine P B)

def Frequent (k : ℕ) :=
  Fintype.card (Low.Mat P B k × Col P B k × Col P B k) ≤ P.eval k *
    hits (fun z : Low.Mat P B k × Col P B k × Col P B k ↦
      ISIS (tensor z.1) (syndrome z.2.1 z.2.2) (B.eval k) (F k z.1 z.2.1 z.2.2))

theorem frequent_iff (k : ℕ) : Frequent P B F k ↔ Low.Dense P B F k := by
  have he : solves (F k) (B.eval k) = (fun z : Low.Mat P B k × Col P B k × Col P B k ↦
      ISIS (tensor z.1) (syndrome z.2.1 z.2.2) (B.eval k) (F k z.1 z.2.1 z.2.2)) := by
    funext z
    exact propext (solves_iff _ _ _ _ _)
  rw [Low.Dense,he]
  rfl

theorem implication (O : ∀ k, ViewObserver k) {C : Polynomial ℕ}
    (hd : Small O C) (hs : Low.Efficient P B F)
    (hp : ∀ᶠ k in Filter.atTop, Frequent P B F k)
    (hn : ¬negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k)))) :
    ¬HardAt (fun k ↦ trials (trialsPoly P) k * Tensor.width k) := by
  intro hl
  apply hn
  apply Low.circular P B F O hl hd hs
  filter_upwards [hp] with k hk
  exact (frequent_iff P B F k).mp hk

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid.Structured
