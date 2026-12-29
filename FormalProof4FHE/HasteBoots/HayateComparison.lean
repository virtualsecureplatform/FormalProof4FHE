module
public import FormalProof4FHE.HasteBoots.HayateRadix
public import FormalProof4FHE.HasteBoots.HayateRegistry

@[expose] public section
/-!
# From GKR tuple containment to canonical digits

A registration gives the column order at a scalar address and
checks every public table row. These conditions can be checked
without knowing whether any private tuple occurs in the table.
Both ciphertext halves and all thirteen switching jobs use
the same candidate as the other checks of that role.
-/
namespace FormalProof4FHE.HasteBoots.HayateComparison

open HayateGoldSix (K)
open HayateBase (up)
open HayateRadix
open HayateGrand (Job)
open HayateGkr (Data)
open RadixCanonicity (modulusDigit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {I : Type} {n : ℕ} {i : I}

/-- The table check is one-sided. Permuting or repeating valid rows
    cannot introduce a noncanonical value. -/
def cell (job : Job I n) (u : I) (l : Fin (2^n)) (xs : List K)
    (allowed : List K → Prop) :=
  List.ofFn (job.tuples u l) = xs ∧ ∀ r, allowed (List.ofFn (job.table r))

theorem get {job : Job I n} {l : Fin (2^n)} {xs : List K} {allowed : List K → Prop}
    (h : cell job i l xs allowed) (ok : job.valid i) : allowed xs := by
  obtain ⟨r,same⟩ := ok l
  rw [← h.1,same]
  exact h.2 r

def loTable (xs : List K) := ∃ x y, xs = [x,y] ∧ low x y
def hiTable (xs : List K) := ∃ x, xs = [x] ∧ high x
def guardTable (xs : List K) := ∃ x, xs = [x] ∧ nonzero x

structure Main (s : Data I 17 n) (u : I) (l : Fin (2^(n+1))) (half : Fin 2)
    (a : Fin 8 → F) (flag : K) : Prop where
  lo : ∀ j : Fin 4, cell (s.tasks ⟨9*half.val+j.val,by omega⟩) u l
    [up (a ⟨j.val,by omega⟩),flag] loTable
  hi : ∀ j : Fin 4, cell (s.tasks ⟨9*half.val+4+j.val,by omega⟩) u l
    [up (a ⟨4+j.val,by omega⟩)] hiTable
  last : cell (s.tasks ⟨9*half.val+8,by omega⟩) u l [guard a flag] guardTable

theorem Main.checks {s : Data I 17 n} {l : Fin (2^(n+1))} {half : Fin 2}
    {a : Fin 8 → F} {flag : K} (h : Main s i l half a flag) (ok : s.valid i) :
    ByteChecks a flag := by
  constructor
  · intro j
    obtain ⟨x,y,eq,hx⟩ := get (h.lo j) (ok _)
    simp only [List.cons.injEq,and_true] at eq
    rwa [eq.1,eq.2]
  · intro j
    obtain ⟨x,eq,hx⟩ := get (h.hi j) (ok _)
    simp only [List.cons.injEq,and_true] at eq
    rwa [eq]
  · obtain ⟨x,eq,hx⟩ := get h.last (ok _)
    simp only [List.cons.injEq,and_true] at eq
    rwa [eq]

def firstTable (xs : List K) := ∃ x : Fin 32,
  xs = [(x.val : K),((outgoing 0 x.val 0 : ℕ) : K)]

def middleTable (l : ℕ) (xs : List K) := ∃ (x : Fin 32) (b : Fin 2),
  xs = [(x.val : K),(b.val : K),((outgoing l x.val b.val : ℕ) : K)]

def lastTable (xs : List K) := ∃ (x : Fin 32) (b : Fin 2),
  x.val+b.val ≤ modulusDigit p 32 12 ∧ xs = [(x.val : K),(b.val : K)]

structure Switch (s : Data I 12 n) (u : I) (l : Fin (2^(n+1)))
    (a : Fin 13 → F) (b : Fin 12 → F) : Prop where
  first : cell (s.tasks 0) u l [up (a 0),up (b 0)] firstTable
  middle : ∀ j : Fin 11, cell (s.tasks j.succ.castSucc) u l
    [up (a j.succ.castSucc),up (b j.castSucc),up (b j.succ)] (middleTable (j.val+1))
  last : cell (s.tasks (Fin.last 12)) u l
    [up (a (Fin.last 12)),up (b (Fin.last 11))] lastTable

theorem interior (b : Fin 12 → F) (i : Fin 12) : extend b i.castSucc.succ = b i := by
  rw [extend,Fin.cons_succ,Fin.snoc_castSucc]

theorem Switch.checks {s : Data I 12 n} {l : Fin (2^(n+1))}
    {a : Fin 13 → F} {b : Fin 12 → F} (h : Switch s i l a b) (ok : s.valid i) :
    KeyChecks a b := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · obtain ⟨x,eq⟩ := get h.first (ok _)
    simp only [List.cons.injEq,and_true] at eq
    refine ⟨x,0,eq.1,?_,?_⟩
    · simpa using congrArg up (ends b).1
    · exact (congrArg up (interior b 0)).trans eq.2
  · refine Fin.lastCases ?_ (fun v => ?_) k
    · obtain ⟨x,c,hc,eq⟩ := get h.last (ok _)
      simp only [List.cons.injEq,and_true] at eq
      refine ⟨x,c,eq.1,(congrArg up (interior b (Fin.last 11))).trans eq.2,?_⟩
      change up (extend b (Fin.last 13)) = ((outgoing 12 x.val c.val : ℕ) : K)
      rw [(ends b).2,map_zero,outgoing,ite_eq_right (not_lt.mpr hc),Nat.cast_zero]
    · obtain ⟨x,c,eq⟩ := get (h.middle v) (ok _)
      simp only [List.cons.injEq,and_true] at eq
      exact ⟨x,c,eq.1,(congrArg up (interior b v.castSucc)).trans eq.2.1,
        (congrArg up (interior b v.succ)).trans eq.2.2⟩

end
end FormalProof4FHE.HasteBoots.HayateComparison
