module
public import FormalProof4FHE.HasteBoots.HayateLocations

@[expose] public section
/-!
# Checking public addresses instead of private lookup tuples

Represent the constant and all physical-row coefficients of one
lookup column explicitly. In repeated and padded blocks this uses
exactly the address or zero specified by the registry. Testing
the coefficients suffices for every reconstructed word and every
inner index. Independently, an honestly encoded public row is
identical in all candidates of the common list.
-/
namespace FormalProof4FHE.HasteBoots.HayateRouting

open HayateGoldSix (K)
open HayateRadix (F)
open HayateBase (rows up)
open HayateBundles (Tuple Code Matrix)
open HayateCandidates (polynomial recovered degree)
open HayateLocations (Located)
open HayateRegistry (Registry Column)
open HayatePullback (concat get)
open HayateStack (stack)
open HayateSparse (Trace)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {r d w g j n : ℕ} {u : Tuple r} {a : Code w d} {ys : Matrix w r}

def native (d : ℕ) (u : Tuple r) :=
  ∀ i l, up (rows d u i l) = Trace.rows (d := d) u i l

theorem native_of (base : HayateBase.overBase a ys) (mem : u ∈ a.list ys) :
    native d u := HayateBase.recover base mem

def publicRow (a : Code w d) (ys : Matrix w r) (i : Fin r) (v : ℕ → F) :=
  ∀ j, (polynomial d (up ∘ v)).eval (a.xs j) = ys i j

theorem pinned {i : Fin r} {v : ℕ → F} (h : publicRow a ys i v)
    (mem : u ∈ a.list ys) (l : ℕ) (lt : l < 2^d) : rows d u i l = v l := by
  obtain ⟨deg,s,sz,same⟩ := (a.mem _ _).mp mem
  have bound : 2^d ≤ a.threshold := (WhirClassicalRounds.numeric a.check.cert).1.1
  have pos : 0 < 2^d := by positivity
  have eq : u i = polynomial d (up ∘ v) :=
    WhirIncidence.unique_on a.xs (ys i) a.inj s (D := 2^d-1) (by omega)
      (by have := deg i; omega) (by have := degree d (up ∘ v); omega)
      (fun z hz => same z hz i) (fun z _ => h z)
  change HayateBase.read (HayateCandidates.row d (u i) l) = _
  rw [eq,recovered _ _ _ lt]
  exact HayateBase.read_cast _

/-- The constant has coordinate none. Each physical row has one
    separate coordinate, even when several logical rows share it. -/
abbrev Form (r : ℕ) := Option (Fin r) → K

def evaluate (x : Fin r → K) : Form r →ₗ[K] K where
  toFun f := f none + ∑ i, x i * f (some i)
  map_add' := by
    intro a b
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' := by
    intro c b
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)

def literal (z : K) : Form r := fun i => if i = none then z else 0
def wire (i : Fin r) : Form r := fun j => if j = some i then 1 else 0

@[simp] theorem eval_literal (x : Fin r → K) (z : K) : evaluate x (literal z) = z := by
  simp [evaluate,literal]

@[simp] theorem eval_wire (x : Fin r → K) (i : Fin r) : evaluate x (wire i) = x i := by
  simp [evaluate,wire]

def symbol (addr : Fin g → Fin r) (route : Option (Fin g)) : Form r :=
  get route (fun i => wire (addr i))

theorem eval_symbol (x : Fin r → K) (addr : Fin g → Fin r) (route : Option (Fin g)) :
    evaluate x (symbol addr route) = get route (x ∘ addr) := by
  cases route <;> simp [symbol,HayatePullback.get]

def project (addr : Fin g → Fin r) (c : Column g) (gate block : ℕ) : Form r :=
  literal c.constant + ∑ l, c.scales l • symbol addr (c.route l gate block)

variable (s : Registry r d g j n) {z gate block l : ℕ}

theorem routed (pos : Located s.layout d z gate block l) (c : Column g) (u : Tuple r) :
    c.row d s.layout (s.rows u) z =
      evaluate (fun i => Trace.rows (d := d) u i l) (project s.addr c gate block) := by
  simp only [project,map_add,eval_literal,map_sum,map_smul,eval_symbol,smul_eq_mul]
  unfold Column.row
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro i _
  rw [stack,pos.which,pos.localIndex,concat,Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt pos.fits,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt pos.fits]
  cases c.route i gate block <;> rfl

def registered (index : Fin (j+1)) (gate block : ℕ)
    (xs : List (Form r)) (valid : List K → Prop) :=
  List.ofFn (fun h => project s.addr ((s.tasks index).source h) gate block) = xs ∧
    ∀ h, valid (List.ofFn ((s.tasks index).table h))

theorem cell {index : Fin (j+1)} {xs : List (Form r)} {valid : List K → Prop}
    {a : Fin (2^(n+1))} (pos : Located s.layout d a.val gate block l)
    (ok : registered s index gate block xs valid) (u : Tuple r) :
    HayateComparison.cell (s.data.tasks index) u a
      (xs.map (evaluate (fun i => Trace.rows (d := d) u i l))) valid := by
  refine ⟨?_,ok.2⟩
  rw [← ok.1,List.map_ofFn]
  apply congrArg List.ofFn
  funext h
  exact routed s pos _ u

theorem baseCell {index : Fin (j+1)} {xs : List (Form r)} {valid : List K → Prop}
    {a : Fin (2^(n+1))} (pos : Located s.layout d a.val gate block l)
    (ok : registered s index gate block xs valid) (base : native d u) :
    HayateComparison.cell (s.data.tasks index) u a
      (xs.map (evaluate (fun i => up (rows d u i l)))) valid := by
  simp only [base _ _]
  exact cell s pos ok u

end
end FormalProof4FHE.HasteBoots.HayateRouting
