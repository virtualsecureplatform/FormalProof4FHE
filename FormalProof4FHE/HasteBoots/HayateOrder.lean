module
public import FormalProof4FHE.HasteBoots.HayateSession

@[expose] public section
/-!
# Causality from a transcript of successive messages

A request is made after appending a message to a transcript. Auxiliary
operations may use oracle domains reserved for hashing and other roles.
The request constructor can inspect earlier answers. No response needs
to be part of the submitted proof. With prefix-preserving addresses,
equal current messages and agreement outside this round imply equal
past answers, even if those answers are absent from the current frame.
-/
namespace FormalProof4FHE.HasteBoots.HayateOrder

open HayateProfiles (Tape)
open HayateAddress (Leaf Schedule Program)
open HayateSecurity (Event)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

structure Transcript (D : Type) (W : QReg → Type) (bs : List Bool) where
  tag : D → Option (Fin bs.length)
  request : Fin bs.length → (D → Tape) → Leaf W → List Tape → D
  tagged : ∀ i f l xs, tag (request i f l xs) = some i

namespace Transcript

variable {D A : Type} {W : QReg → Type} {bs : List Bool}
    (t : Transcript D W bs) (f : D → Tape) (l : Leaf W)

def history : ℕ → List Tape
  | 0 => []
  | n+1 =>
    let xs := history n
    if h : n < bs.length then xs ++ [f (t.request ⟨n,h⟩ f l xs)] else xs

def query (i : Fin bs.length) (f : D → Tape) (l : Leaf W) :=
  t.request i f l (t.history f l i.val)

theorem step (i : Fin bs.length) :
    t.history f l (i.val + 1) = t.history f l i.val ++ [f (t.query i f l)] := by
  rw [history]
  simp only [i.isLt,dite_true,query]

theorem size (n : ℕ) (hn : n ≤ bs.length) : (t.history f l n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [t.step f l ⟨n,hn⟩,List.length_append,List.length_singleton]
    exact congrArg (· + 1) (ih (by omega))

theorem take (n m : ℕ) (hn : n ≤ m) (hm : m ≤ bs.length) :
    (t.history f l m).take n = t.history f l n := by
  induction m with
  | zero => simp [Nat.eq_zero_of_le_zero hn,history]
  | succ m ih =>
    by_cases eq : n = m + 1
    · rw [eq]
      exact List.take_of_length_le (t.size f l _ hm).le
    have bound : n ≤ (t.history f l m).length := by rw [t.size f l m (by omega)]; omega
    rw [t.step f l ⟨m,hm⟩,List.take_append_of_le_length bound]
    exact ih (by omega) (by omega)

def prior := ∀ i j : Fin bs.length, i ≤ j → ∀ f g,
  (∀ z, t.tag z ≠ some j → f z = g z) → t.request i f = t.request i g

theorem before (indep : t.prior) (i : Fin bs.length) (g : D → Tape)
    (agree : ∀ z, t.tag z ≠ some i → f z = g z)
    (n : ℕ) (hn : n ≤ i.val) : t.history f l n = t.history g l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let j : Fin bs.length := ⟨n,by omega⟩
    have lt : j < i := hn
    have earlier : t.tag (t.query j g l) ≠ some i := by
      rw [query,t.tagged]
      exact fun eq => lt.ne (Option.some.inj eq)
    rw [t.step f l j,t.step g l j,ih (by omega)]
    have eq : t.query j f l = t.query j g l := by
      rw [query,query,indep j i lt.le f g agree,ih (by omega)]
    rw [eq,agree _ earlier]

def schedule : Schedule D W bs where
  domain i z := t.tag z = some i
  pick := t.query
  inside i f l := t.tagged i f l _

theorem causal (indep : t.prior) : t.schedule.causal := by
  intro i f g same
  funext l
  change t.query i f l = t.query i g l
  rw [query,query,indep i i le_rfl f g same,t.before f l indep i g same _ le_rfl]

theorem raw : t.schedule.raw f l = t.history f l bs.length := by
  apply List.ext_getElem
  · rw [Schedule.length,t.size f l _ le_rfl]
  intro i hi hi'
  have lt : i < bs.length := hi.trans_eq (t.schedule.length f l)
  have val := congrArg (fun a : List Tape => a[i]?)
    (t.take f l (i+1) bs.length lt le_rfl)
  rw [List.getElem?_take_of_lt (by omega),t.step f l ⟨i,lt⟩,
    List.getElem?_append_right (by rw [t.size f l _ lt.le]),
    t.size f l _ lt.le,Nat.sub_self,List.getElem?_eq_getElem hi'] at val
  apply Option.some.inj
  rw [val]
  simp only [schedule,Schedule.raw,List.getElem_ofFn,List.getElem?_cons_zero]

theorem reached (i : Fin bs.length) :
    t.query i f l = t.request i f l ((t.schedule.raw f l).take i.val) := by
  rw [t.raw,t.take f l _ _ i.isLt.le le_rfl]
  rfl

def extendsPrefix := ∀ (i j : Fin bs.length), j < i → ∀ f g l a xs ys,
  t.request i f l xs = t.request i g a ys →
  t.request j f l (xs.take j.val) = t.request j g a (ys.take j.val)

theorem previous (keep : t.extendsPrefix) (i : Fin bs.length) (g : D → Tape) (a : Leaf W)
    (same : ∀ z, t.tag z ≠ some i → f z = g z) (eq : t.query i f l = t.query i g a) :
    t.history f l i.val = t.history g a i.val := by
  have p (j : Fin bs.length) (lt : j < i) : f (t.query j f l) = g (t.query j g a) := by
    have e := keep i j lt f g l a _ _ eq
    rw [t.take f l _ _ lt.le i.isLt.le,t.take g a _ _ lt.le i.isLt.le] at e
    rw [query,e,same _ (by rw [t.tagged];exact fun h => lt.ne (Option.some.inj h))]
    rfl
  suffices all : ∀ n, n ≤ i.val → t.history f l n = t.history g a n from all _ le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    let j : Fin bs.length := ⟨n,by omega⟩
    rw [t.step f l j,t.step g a j,ih (by omega),p j hn]

variable (v : Program D A W bs) (allowed : Event D W)

def interprets := ∀ (i : Fin bs.length) f g l a xs, allowed f l → allowed g a →
  (∀ z, t.tag z ≠ some i → f z = g z) → xs.length = i.val →
  t.request i f l xs = t.request i g a xs →
    ((v f l).current xs).bad = ((v g a).current xs).bad

theorem resolved (keep : t.extendsPrefix) (read : t.interprets v allowed) (ok : allowed f l) :
    t.schedule.resolved v allowed f l := by
  intro i g a good same eq
  have old := t.previous f l keep i g a same eq
  rw [Schedule.test,Schedule.test,t.raw,t.raw,t.take f l _ _ i.isLt.le le_rfl,
    t.take g a _ _ i.isLt.le le_rfl,old]
  apply read i f g l a _ ok good same (t.size g a _ i.isLt.le)
  rw [← old]
  change t.request i f l _ = t.request i g a _ at eq
  rw [old] at eq ⊢
  exact eq

end Transcript
end
end FormalProof4FHE.HasteBoots.HayateOrder
