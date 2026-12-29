module
public import FormalProof4FHE.HasteBoots.HayateSnapshots
public import FormalProof4FHE.HasteBoots.HayateAuthenticated

@[expose] public section
/-!
# Applying classical snapshot protection to both native packets

Each source commitment and each extension root has its own registration
time. The batch capacity covers even a simultaneous declaration of
all these roots, without identifying duplicate groups or table slots.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeclarations

open InputIndexedOracle OracleMachine WhirSharedMachine
open WhirMerkleCache (cache)
open WhirMultiProof (Cache targets)
open HayateSnapshots (Watch Reader registered lost)
open HayateLeaves (Tree)
open HayateInitial (Source)
open HayateAuthenticated (Main Key)
open HayateEta (beta)
open HayateSuffix (bits)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

variable {prof : Protocol16BlowupProfile} {g r b : ℕ} {lift : Bool}
    {S A : Type} (step : S → Command S A) (start : S) (q : ℕ) (read : Reader S A)

theorem count (s : Source lift b r) (p : s.Proof) : s.count ≤ r := by
  calc
    s.count = ∑ _ : Fin s.count, (1 : ℕ) := by simp
    _ ≤ ∑ i, s.layout.rows i := Finset.sum_le_sum (fun i _ => (p.valid.sizes i).1)
    _ = r := s.size

theorem keyCount (s : Source false b r) : s.count = r :=
  (s.layout.switch_size s.mode).symm.trans s.size

theorem capacity (m : Main prof r) (v : Key prof g)
    (sz : r ≤ 138*1024+192) (small : g ≤ 1024) :
    m.source.count + v.source.count + 5 ≤ 2^18 := by
  have h := count _ m.blocks
  rw [keyCount v.source]
  omega

/-- Heights in verifier order. The later WHIR domains shrink
by the cumulative domain shifts, independently of the number
of variables folded in the preceding polynomials. -/
theorem heights (p : Protocol16BlowupProfile) :
    [bits p true 0,bits p true 1,bits p true 2,bits p true 3,
      bits p false 0,bits p false 1,bits p false 2] =
      [18,14,12,10,11,8,8].map (· + beta p) := by
  cases p <;> decide +kernel

theorem depths (p : Protocol16BlowupProfile) :
    18 + beta p ≤ 21 ∧ 11 + beta p ≤ 21 ∧ bits p true 1 ≤ 21 ∧
    bits p true 2 ≤ 21 ∧ bits p true 3 ≤ 21 ∧ bits p false 1 ≤ 21 ∧ bits p false 2 ≤ 21 := by
  cases p <;> decide +kernel

variable (u : World)

theorem recorded (i : Fin (q+1)) (a : Watch)
    (hit : let batch := read i (history step i start u) (cache step start i u)
           ∃ j, batch.entry j = a) :
    registered step start q read u (cache step start i u) (a.set (cache step start i u)) := by
  obtain ⟨j,rfl⟩ := hit
  exact ⟨i,rfl,HayateSnapshots.Batch.sub _ _ j⟩

def initial (s : Source lift b r) :=
  ∀ i, registered step start q read u (s.old i)
    (HayateRoots.watch s.layout.lift s.layout.ctx (s.old i) (s.layout.commit i) b)

def later (t : Tree) (depth : ℕ) :=
  registered step start q read u t.old (targets t.old t.root depth)

variable (m : Main prof r) (v : Key prof g)

def main :=
  initial step start q read u m.source ∧
  later step start q read u m.tail.first.tree (bits prof true 1) ∧
  later step start q read u m.tail.second.tree (bits prof true 2) ∧
  later step start q read u m.tail.third.tree (bits prof true 3)

def key :=
  initial step start q read u v.source ∧
  later step start q read u v.tail.first.tree (bits prof false 1) ∧
  later step start q read u v.tail.second.tree (bits prof false 2)

variable (safe : ¬ lost step start q read u)
include safe

theorem first {s : Source lift b r} (h : initial step start q read u s) :
    ¬ s.loss (cache step start q u) := by
  rintro ⟨i,e⟩
  exact safe ⟨_,_,h i,e⟩

theorem rest {t : Tree} {depth : ℕ} (h : later step start q read u t depth) :
    ¬ t.changed depth (cache step start q u) :=
  fun e => safe ⟨_,_,h,e⟩

theorem main_safe (h : main step start q read u m) : ¬ m.loss (cache step start q u) := by
  obtain ⟨one,two,three,four⟩ := h
  exact not_or.mpr ⟨first _ _ _ _ _ safe one,not_or.mpr ⟨rest _ _ _ _ _ safe two,
    not_or.mpr ⟨rest _ _ _ _ _ safe three,rest _ _ _ _ _ safe four⟩⟩⟩

theorem key_safe (h : key step start q read u v) : ¬ v.loss (cache step start q u) := by
  obtain ⟨one,two,three⟩ := h
  exact not_or.mpr ⟨first _ _ _ _ _ safe one,
    not_or.mpr ⟨rest _ _ _ _ _ safe two,rest _ _ _ _ _ safe three⟩⟩

omit safe in
theorem uniform (le : q ≤ 2^64) :
    ∃ bad : Set World, law bad ≤ 1/2^319 ∧
      ∀ u ∉ bad, ∀ {prof r g} (m : Main prof r) (v : Key prof g),
        main step start q read u m → key step start q read u v →
          ¬ (m.loss (cache step start q u) ∨ v.loss (cache step start q u)) := by
  refine ⟨_,(HayateSnapshots.bound step start q read).trans (HayateSnapshots.numeric q le),?_⟩
  intro u good prof r g m v hm hv
  exact not_or.mpr ⟨main_safe _ _ _ _ _ _ good hm,key_safe _ _ _ _ _ _ good hv⟩

end
end FormalProof4FHE.HasteBoots.HayateDeclarations
