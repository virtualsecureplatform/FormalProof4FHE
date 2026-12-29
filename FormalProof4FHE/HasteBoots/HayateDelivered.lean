module
public import FormalProof4FHE.HasteBoots.HayateRemoveInspection

@[expose] public section
/-!
# Which submitted messages suffice for a challenge

Count the preceding draws from the start of the component.
The statements use the same public input for any reconstruction
of the candidate pool. Values supplied at the end of a proof
are absent from the list of messages.
-/
namespace FormalProof4FHE.HasteBoots.HayateDelivered

open HayateGuide (Guide)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateProfiles (Tape)
open HayateScript (Script)
open HayatePacked (Shape Rows)
open HayateNative (Product FusedGate Prefix Batch Fused Prefixed Switching)
open HayateSingle (Plain)
open HayateComponentPrefix (pair)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {P A B : Type} {bs cs : List Bool} {f : P → Script A bs}
    {g : P → Script B cs}

theorem bind (first : Guide f) (next : P → A → Script B cs)
    (second : Guide (fun z : P × A => next z.1 z.2)) (p q : P) (l : List Tape)
    (one : l.length < bs.length → first.view p l = first.view q l)
    (two : bs.length ≤ l.length →
      second.view (p,(f p).run l) (l.drop bs.length) =
        second.view (q,(f q).run l) (l.drop bs.length)) :
    (first.bind next second).view p l = (first.bind next second).view q l := by
  by_cases h : l.length < bs.length
  · simp only [Guide.bind,ite_eq_left h,one h]
  simp only [Guide.bind,ite_eq_right h,two (le_of_not_gt h)]

theorem both (a : Guide f) (b : Guide g) (p q : P) (l : List Tape)
    (one : l.length < bs.length → a.view p l = a.view q l)
    (two : bs.length ≤ l.length → b.view p (l.drop bs.length) = b.view q (l.drop bs.length)) :
    (pair a b).view p l = (pair a b).view q l :=
  bind _ _ _ p q l one two

theorem sequence (n : ℕ) (f : P → Fin n → Script A bs)
    (g : ∀ i, Guide (fun p => f p i)) (p q : P) (l : List Tape)
    (eq : ∀ i : Fin n, i.val * bs.length ≤ l.length →
      l.length < (i.val+1)*bs.length →
      (g i).view p (l.drop (i.val * bs.length)) =
        (g i).view q (l.drop (i.val * bs.length))) :
    (Guide.sequence n f g).view p l = (Guide.sequence n f g).view q l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [Guide.sequence]
    apply bind
    · intro h
      simpa only [Fin.val_zero,Nat.zero_mul,List.drop_zero] using
        eq 0 (by simp) (by simpa using h)
    intro h
    apply ih
    intro i lo hi
    rw [List.length_drop] at lo hi
    have z := eq i.succ (by rw [Fin.val_succ,Nat.succ_mul]; omega)
      (by rw [Fin.val_succ,Nat.succ_mul]; omega)
    rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm,← List.drop_drop] at z
    exact z

def each {n : ℕ} (len : ℕ) (f : Fin n → ℕ → A) (i : ℕ) (j : Fin n) :=
  if j.val * len ≤ i ∧ i < (j.val+1) * len then some (f j (i - j.val*len)) else none

theorem atIndex {n : ℕ} {a b : Fin n → ℕ → A} {len : ℕ} {l : List Tape}
    (eq : each len a l.length = each len b l.length) (i : Fin n) (lo : i.val * len ≤ l.length)
    (hi : l.length < (i.val+1) * len) :
    a i (l.drop (i.val*len)).length = b i (l.drop (i.val*len)).length := by
  simpa only [each,ite_eq_left (And.intro lo hi),Option.some.injEq,List.length_drop]
    using congrFun eq i

variable {r d n t k e h : ℕ} {I J T : Type} [Fintype T] {s : Shape J T}

def packed (u : HayateZero.Proof s n) (i : ℕ) :
    (Fin 8 → s.Msg) × (Fin n → HayatePackedPrefix.Suffix s) :=
  (if 1 ≤ i then u.first else 0,
    fun j : Fin n => if j.val + 2 ≤ i then u.rest j else 0)

theorem zero (p : Pool I) (a : I → Rows J (n+1))
    (u v : HayateZero.Proof s n) (l : List Tape) (eq : packed u l.length = packed v l.length) :
    (HayatePackedPrefix.guide s).view (p,a,u) l =
      (HayatePackedPrefix.guide s).view (p,a,v) l :=
  congrArg (fun x => (p,a,x)) eq

def plain (u : Plain r d n t) (i : ℕ) := (u.data,packed u.proof i)

theorem simple (bs : List Bool) (p : Pool (Tuple r)) (u v : Plain r d n t)
    (l : List Tape) (eq : plain u l.length = plain v l.length) :
    (HayateComponentPrefix.plain (bs := bs)).view (p,u) l =
      (HayateComponentPrefix.plain (bs := bs)).view (p,v) l := by
  obtain ⟨data,h⟩ := Prod.mk.inj eq
  simp only [HayateComponentPrefix.plain,Guide.pull,data]
  exact zero _ _ _ _ _ h

def product (u : Product r d n) (i : ℕ) := (u.tables,packed u.messages i)

theorem multiple (bs : List Bool) (p : Pool (Tuple r)) (u v : Product r d n)
    (l : List Tape) (eq : product u l.length = product v l.length) :
    (HayateComponentPrefix.product (bs := bs)).view (p,u) l =
      (HayateComponentPrefix.product (bs := bs)).view (p,v) l := by
  obtain ⟨data,h⟩ := Prod.mk.inj eq
  simp only [HayateComponentPrefix.product,Guide.pull,data]
  exact zero _ _ _ _ _ h

end
end FormalProof4FHE.HasteBoots.HayateDelivered
