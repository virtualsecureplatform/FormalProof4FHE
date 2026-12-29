module
public import FormalProof4FHE.HasteBoots.HayateGuide
public import FormalProof4FHE.HasteBoots.HayateBatchScript

@[expose] public section
/-!
# The BatchFold prefix before each challenge

The gamma and rho tests need the requests and received word only.
The next tests use the projective messages up to and including the
current variable. None uses the eventual vector of row evaluations.
-/
namespace FormalProof4FHE.HasteBoots.HayateBatchPrefix

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateBatchFold (Requests)
open HayateQuantumBatchFold
open HayateBundles HayateSparse HayateBatchScript
open HayateGuide (Guide mapped)
open HayateLoop (Tests loop)
open HayateScript (Script)
open WhirBatchFold (Bank)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {n d s m r q w : ℕ} (a : Code n d) (ys : Matrix n r)
    (b c : Batch d s m r q w)

def fixed (i : ℕ) :=
  b.req = c.req ∧ ∀ j : Fin d, j.val + 2 ≤ i → b.sent j = c.sent j

theorem smaller {i l : ℕ} (h : fixed b c i) (le : l ≤ i) : fixed b c l :=
  ⟨h.1,fun j hj => h.2 j (hj.trans le)⟩

variable (raw : Fin (d+2) → Tape) (v : Bank K r)
    (z : State K d s m r q w)

theorem coeff (l : Fin (d+2)) (h : fixed b c l.val) (eq : z.toPacket = (c.trace raw).packet v) :
    ({z with toPacket := (b.trace raw).packet v} : State K d s m r q w).coeff l =
      z.coeff l := by
  simp only [State.coeff,eq,Trace.packet,Batch.trace]
  split
  · exact h.2 _ (by simp; omega)
  rfl

theorem advance (l : Fin (d+2)) (h : fixed b c l.val)
    (eq : z.toPacket = (c.trace raw).packet v) (x : K) :
    step l {z with toPacket := (b.trace raw).packet v} x =
      {step l z x with toPacket := (b.trace raw).packet v} := by
  have re : z.req = b.req := (congrArg Packet.req eq).trans h.1.symm
  unfold step
  split
  · rfl
  split
  · rw [re]; rfl
  rw [coeff b c raw v z l h eq]

theorem state {l : ℕ} (le : l ≤ d+2) (h : fixed b c l) :
    (b.trace raw).read v l =
      {((c.trace raw).read v l) with toPacket := (b.trace raw).packet v} := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have ok := smaller b c h (Nat.le_succ l)
    have prev := ih (by omega) ok
    have same := ((c.trace raw).shape v l (by omega)).1
    unfold Trace.read at *
    rw [HayateReplay.Machine.run,HayateReplay.Machine.run]
    simp only [show l < d+2 by omega,↓reduceDIte,Trace.answers]
    rw [prev]
    exact advance b c raw v _ ⟨l,by omega⟩ ok same _

theorem marked (i : Fin (d+2)) (h : fixed b c i.val) :
    mark i ((b.trace raw).read v i.val) = mark i ((c.trace raw).read v i.val) := by
  rw [state b c raw v i.isLt.le h]
  let z := (c.trace raw).read v i.val
  have same : z.toPacket = (c.trace raw).packet v := ((c.trace raw).shape v _ i.isLt.le).1
  have hc := coeff b c raw v z i h same
  change mark i {z with toPacket := (b.trace raw).packet v} = mark i z
  unfold mark
  rw [hc]
  simp only [State.discrepancy,State.left,State.right,same,Trace.packet,Batch.trace,h.1]
  rfl

theorem risk (i : Fin (d+2)) (h : fixed b c i.val) :
    (b.trace raw).risk a ys i = (c.trace raw).risk a ys i := by
  simp only [Trace.risk,marked b c raw _ i h]

theorem loop_eq {l : ℕ} (f g : Tests l) (xs : List Tape)
    (early : xs.length < l)
    (eq : ∀ (i : Fin l), i.val = xs.length → ∀ x, (f i x).1.bad = (g i x).1.bad) :
    ((loop l f).current xs).bad = ((loop l g).current xs).bad := by
  induction l generalizing xs with
  | zero => omega
  | succ l ih =>
    cases xs with
    | nil => exact eq 0 rfl 0
    | cons x xs =>
      rw [loop,loop,Script.current,Script.current,mapped,mapped]
      exact ih _ _ xs (Nat.lt_of_succ_lt_succ early) (fun i hi y =>
        eq i.succ (by simp [hi]) (Fin.cons x y))

theorem current (xs : List Tape) (early : xs.length < (bill d).length) (h : fixed b c xs.length) :
    ((b.program a ys).current xs).bad = ((c.program a ys).current xs).bad := by
  cases xs with
  | nil =>
    apply congrArg HayateChecks.draw
    exact risk a ys b c 0 0 h
  | cons x xs =>
    change (((loop _ (b.tail a ys x)).map _).current xs).bad =
      (((loop _ (c.tail a ys x)).map _).current xs).bad
    rw [mapped,mapped]
    apply loop_eq
    · simpa only [bill,List.length_cons,List.length_replicate,Nat.succ_lt_succ_iff] using early
    intro i hi y
    apply congrArg HayateChecks.draw
    exact risk a ys b c (Fin.cons x y) i.succ (by simpa [hi] using h)

def visible (i : ℕ) := (b.req,fun j : Fin d => if j.val + 2 ≤ i then b.sent j else 0)

theorem known (i : ℕ) (eq : visible b i = visible c i) : fixed b c i := by
  obtain ⟨req,e⟩ := Prod.mk.inj eq
  exact ⟨req,fun j h => by simpa only [ite_eq_left h] using congrFun e j⟩

def guide : Guide (fun z : Code n d × Matrix n r × Batch d s m r q w =>
    z.2.2.program z.1 z.2.1) where
  Data := Code n d × Matrix n r × Requests K s m r q w × (Fin d → K × K)
  view z xs := (z.1,z.2.1,visible z.2.2 xs.length)
  determined := by
    rintro ⟨a,u,x⟩ ⟨b,v,y⟩ xs h e
    obtain ⟨rfl,rfl,eq⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    exact current a u x y xs h (known x y _ eq)

end
end FormalProof4FHE.HasteBoots.HayateBatchPrefix
