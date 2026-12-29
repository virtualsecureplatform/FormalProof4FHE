module
public import FormalProof4FHE.HasteBoots.HayateGuide
public import FormalProof4FHE.HasteBoots.HayateProducts

@[expose] public section
/-!
# Prefixes of packed ZeroCheck and the six shared-key repetitions

The equality weights precede all prover messages of ZeroCheck. Then
the full first vector is available. Each suffix draw sees one more
ordinary message. Repetition uses the same pool and the public
operand tables, with no need for any terminal evaluation.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedPrefix

open HayateGuide (Guide mapped)
open HayateProfiles (Tape)
open HayateCubic (Pool)
open HayatePacked (Shape Rows)
open HayateAtomic (V F)
open HayateScript (Script)
open HayateBundles (Tuple)
open HayateZero (Proof reduced)
open HayateProducts (Result)
open scoped Classical
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 310000

variable {I J T : Type} [Fintype T] {r d t g n : ℕ}
    (s : Shape J T) (p : Pool I)

theorem packed (n : ℕ) (u w : s.Messages n) (a : I → Rows J n) (start : V)
    (xs : List Tape) (agree : ∀ i : Fin n, i.val ≤ xs.length → u i = w i) :
    (s.play p n u a start).current xs = (s.play p n w a start).current xs := by
  induction n generalizing xs start with
  | zero => rfl
  | succ n ih =>
    have e := agree 0 (Nat.zero_le _)
    cases xs with
    | nil =>
      simp only [Shape.play,HayateAtomic.play,Script.narrow,Script.map,Script.bind,
        List.replicate_succ,Script.current,e]
    | cons x xs =>
      simp only [Shape.play,HayateAtomic.play,Script.narrow,Script.map,Script.bind,
        List.replicate_succ,Script.current,mapped,e]
      exact ih _ _ _ _ xs (fun i hi => agree i.succ (Nat.succ_le_succ hi))

theorem at_start (u w : Proof s n) (a : I → Rows J (n+1)) :
    (u.play p a).current [] = (w.play p a).current [] := by
  simp only [Proof.play,HayateAtomic.play,Script.narrow,Script.map,Script.bind,
    List.replicate_succ,Script.current]

omit [Fintype T] in
theorem sent (u w : Proof s n) (front : u.first = w.first) : u.sent = w.sent := by
  funext i
  simp only [Proof.sent,front]

theorem hidden (u w : Proof s n) (front : u.first = w.first) (a : Rows J (n+1))
    (x : HayateAtomic.Points n) : u.hidden a x = w.hidden a x := by
  funext c
  simp only [Proof.hidden,Proof.claim,sent s u w front]

theorem at_first (u w : Proof s n) (a : I → Rows J (n+1)) (x : Tape)
    (front : u.first = w.first) :
    ((u.play p a).current [x]).bad = ((w.play p a).current [x]).bad := by
  simp only [Proof.play,HayateAtomic.play,Script.narrow,Script.map,Script.bind,
    List.replicate_succ,Script.current,HayateAtomic.test,hidden s u w front]

theorem at_rest (u w : Proof s n) (a : I → Rows J (n+1)) (x y : Tape) (ys : List Tape)
    (front : u.first = w.first)
    (rest : ∀ i : Fin n, i.val ≤ ys.length → u.rest i = w.rest i) :
    (u.play p a).current (x :: y :: ys) = (w.play p a).current (x :: y :: ys) := by
  simp only [Proof.play,HayateAtomic.play,Script.narrow,Script.map,Script.bind,
    List.replicate_succ,Script.current,mapped,Proof.claim,sent s u w front]
  exact packed (reduced s u.cap) p n u.rest w.rest _ _ ys rest

theorem zero (u w : Proof s n) (a : I → Rows J (n+1)) (xs : List Tape)
    (front : 1 ≤ xs.length → u.first = w.first)
    (rest : ∀ i : Fin n, i.val + 2 ≤ xs.length → u.rest i = w.rest i) :
    ((u.play p a).current xs).bad = ((w.play p a).current xs).bad := by
  cases xs with
  | nil => rw [at_start s p u w]
  | cons x xs =>
    have first := front (by simp)
    cases xs with
    | nil => exact at_first s p u w a x first
    | cons y ys => rw [at_rest s p u w a x y ys first (fun i hi => rest i (by simp; omega))]

abbrev Suffix (s : Shape J T) := Fin ((2*8-1)*(s.degree+1)+1) → F

theorem reveal {α : Type} [Zero α] (a b : α) (prop : Prop)
    [Decidable prop] (h : prop) (eq : (if prop then a else 0) = if prop then b else 0) : a = b := by
  simpa only [ite_eq_left h] using eq

def guide : Guide (fun z : Pool I × (I → Rows J (n+1)) × Proof s n =>
    z.2.2.play z.1 z.2.1) where
  Data := Pool I × (I → Rows J (n+1)) × (Fin 8 → s.Msg) × (Fin n → Suffix s)
  view z xs := (z.1,z.2.1,if 1 ≤ xs.length then z.2.2.first else 0,
    fun i => if i.val+2 ≤ xs.length then z.2.2.rest i else 0)
  determined := by
    rintro ⟨p,a,u⟩ ⟨q,b,w⟩ xs _ e
    obtain ⟨rfl,e⟩ := Prod.mk.inj e
    obtain ⟨rfl,e⟩ := Prod.mk.inj e
    obtain ⟨front,rest⟩ := Prod.mk.inj e
    apply zero
    · intro h
      simpa only [ite_eq_left h] using front
    intro i h
    exact reveal (α := Suffix s) _ _ _ h (congrFun rest i)

abbrev Shared (r d n t g : ℕ) := Pool (Tuple r) × HayateProducts.Proof r d n t g

def shared : Guide (fun z : Shared r d n t g => z.2.play z.1) := by
  let start := (Guide.whole (fun x : Pool (Tuple r) × HayateHadamard.Data r d n t g =>
    HayateShared.Family.play x.1 x.2.family)).pull (fun z : Shared r d n t g => (z.1,z.2.data))
  refine start.bind _ ?_
  refine Guide.map ?_ (B := Result n) (fun (z : Shared r d n t g × HayateCoins.Vector 6) rounds => ⟨z.2,rounds⟩)
  refine Guide.sequence 6 _ ?_
  intro i
  exact (guide (I := Tuple r) (n := n) (HayateHadamard.shape t)).pull (fun z : Shared r d n t g × HayateCoins.Vector 6 =>
    (z.1.1,fun u => z.1.2.data.layer u (z.2 i),z.1.2.proofs i))

end
end FormalProof4FHE.HasteBoots.HayatePackedPrefix
