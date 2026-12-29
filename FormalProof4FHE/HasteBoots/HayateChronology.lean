module
public import FormalProof4FHE.HasteBoots.HayateHistory

@[expose] public section
/-!
# Earlier tapes from a decoded history

Every effective challenge decodes to the prefix through its own
position. The length of this prefix distinguishes the addresses,
including when the same child label is reused. The final parser
only needs the request number within its own role.
-/
namespace FormalProof4FHE.HasteBoots.HayateChronology

open InputIndexedOracle (Input)
open HayateHistory (Page read)
open HayateProfiles (Tape)
open HayateRequests (Reader)
open HayateByteReader (oracle)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

variable {old : Cache} {xs ys : List Input} {x : Input}

def Seen (old : Cache) (xs : List Input) := ∀ i (h : i < xs.length),
  ∃ p, (read xs[i]).read old = some p ∧ p.keys = xs.take (i+1)

theorem empty : Seen old [] := by simp [Seen]

theorem Seen.snoc (ok : Seen old xs) {p : Page} (h : (read x).read old = some p)
    (eq : p.keys = xs ++ [x]) : Seen old (xs ++ [x]) := by
  intro i hi
  by_cases before : i < xs.length
  · rw [List.getElem_append_left before,List.take_append_of_le_length before]
    exact ok i before
  have same : i = xs.length := by simp at hi; omega
  subst i
  rw [List.getElem_append_right le_rfl,List.take_of_length_le (by simp)]
  simp only [Nat.sub_self,List.getElem_cons_zero]
  exact ⟨p,h,eq⟩

theorem Seen.distinct (ok : Seen old xs) : xs.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j h
  obtain ⟨a,ha,sa⟩ := ok i i.isLt
  obtain ⟨b,hb,sb⟩ := ok j j.isLt
  change xs[i.val] = xs[j.val] at h
  rw [h,hb] at ha
  cases Option.some.inj ha
  have eq := congrArg List.length (sa.symm.trans sb)
  rw [List.length_take,List.length_take,min_eq_left i.isLt,min_eq_left j.isLt] at eq
  exact Fin.ext (Nat.succ.inj eq)

theorem Seen.split (ok : Seen old (xs ++ x :: ys)) :
    ∃ p, (read x).read old = some p ∧ p.keys = xs ++ [x] := by
  obtain ⟨p,h,eq⟩ := ok xs.length (by simp)
  rw [List.getElem_append_right le_rfl] at h
  rw [List.take_succ_eq_append_getElem (by simp),List.getElem_append_right le_rfl,
    List.take_append_of_le_length le_rfl,List.take_length] at eq
  simp only [Nat.sub_self,List.getElem_cons_zero] at eq h
  exact ⟨p,h,eq⟩

variable {m : ℕ} {D : Type} (code : D ↪ Input) (names : Fin m → D)

def Segment (old : Cache) (code : D ↪ Input) (names : Fin m → D) :=
  ∃ a b : List Input, Seen old (a ++ List.ofFn (code ∘ names) ++ b)

theorem Segment.unique (h : Segment old code names) : Function.Injective names := by
  obtain ⟨a,b,h⟩ := h
  have nodup := (List.nodup_append.mp (List.nodup_append.mp h.distinct).1).2.1
  have inj := List.nodup_iff_injective_get.mp nodup
  intro i j eq
  have same := inj (a₁ := ⟨i.val,by simp⟩)
    (a₂ := ⟨j.val,by simp⟩) (by simp [eq])
  have e := congrArg Fin.val same
  exact Fin.ext e

def preceding (p : Page) (i : ℕ) :=
  let all := p.keys.dropLast
  all.drop (all.length - i)

theorem Segment.keys (h : Segment old code names) (i : Fin m) :
    ∃ p, (read (code (names i))).read old = some p ∧
      preceding p i.val = ((List.ofFn names).take i.val).map code := by
  obtain ⟨a,b,h⟩ := h
  let l := List.ofFn (code ∘ names)
  have hi : i.val < l.length := by simp [l]
  have h' : Seen old ((a ++ l.take i.val) ++ l[i.val] :: (l.drop (i.val+1) ++ b)) := by
    have eq := List.take_append_drop (i.val+1) l
    rw [List.take_succ_eq_append_getElem hi,List.append_assoc,List.singleton_append] at eq
    rw [← List.cons_append,← List.append_assoc,List.append_assoc a _ (_ :: _),eq]
    exact h
  obtain ⟨p,hp,hk⟩ := h'.split
  simp only [l,List.getElem_ofFn,Function.comp_apply,Fin.eta] at hp
  refine ⟨p,hp,?_⟩
  simp only [preceding,hk,List.dropLast_concat,List.length_append,List.length_take,
    min_eq_left hi.le,Nat.add_sub_cancel,List.drop_left,List.map_take,List.map_ofFn,l]

variable [DecidableEq D] (f : D → Tape)

def prior (p : Page) (g : Input → Tape) (i : ℕ) := (preceding p i).map g

theorem Segment.tapes (h : Segment old code names) (i : Fin m) :
    ∃ p, (read (code (names i))).read old = some p ∧
      prior p (oracle code (Reader.blank f (names i))) i.val = (List.ofFn (f ∘ names)).take i.val := by
  obtain ⟨p,hp,hk⟩ := h.keys code names i
  refine ⟨p,hp,?_⟩
  unfold prior
  rw [hk,List.map_map,← List.map_ofFn,← List.map_take]
  apply List.map_congr_left
  intro x mem
  obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp mem
  rw [List.getElem_ofFn,Function.comp_apply,HayateByteReader.entry,Reader.blank,
    Function.update_of_ne]
  intro same
  have step := congrArg Fin.val (h.unique code names same)
  exact (Nat.ne_of_lt (lt_min_iff.mp hj).1) step

end
end FormalProof4FHE.HasteBoots.HayateChronology
