module
public import FormalProof4FHE.HasteBoots.WhirUsedSources

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrTerminal
open WhirGoldFour (K)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirAuxBuilder (Cell Linear unmask add scale cell constant total value
  read_cell read_scale read_add read_total read_constant)
open WhirPulled (Shape Table query pulled scalar lift read_pulled mle)
open WhirUsedSources (Bank Id source Opens)
open WhirTopFraction (Row cells)
open WhirLookupLayout (slots Req requests assignment)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain child)
noncomputable section

variable {s : Setup} {m n : ℕ} (c : Chain s n m)

/-- The zero-layer case still has the initial fold coordinate. -/
def coordinates : (k : ℕ) → k ≤ s.layers → Fin (k+1) → K
  | 0, _ => fun _ => c.mu
  | k+1, h => Fin.cons (c.layers ⟨k,h⟩).mu (c.layers ⟨k,h⟩).rho

def inputs : (k : ℕ) → k ≤ s.layers → Row s → Fin 4 → Cell
  | 0, _, i =>
    let x := cells s c.stage.top i
    ![x.p0,x.p1,x.q0,x.q1]
  | k+1, h, i => child c ⟨k,h⟩ i

def point := coordinates c s.layers le_rfl
def last := inputs c s.layers le_rfl

theorem layer_point (j : Fin s.layers) :
    coordinates c j.val j.isLt.le = WhirGkrLayout.point c j := by
  rcases j with ⟨_|k,h⟩ <;> rfl

theorem layer_inputs (j : Fin s.layers) :
    inputs c j.val j.isLt.le = WhirGkrLayout.previous c j := by
  rcases j with ⟨_|k,h⟩ <;> rfl

inductive Column (D : Type) where
  | tuple (width : ℕ) (slot : Fin width → D)
  | affine (offset : Goldilocks) (size : ℕ) (terms : Fin size → Goldilocks × D)

variable {D : Type}
def compression (y : K) (v : D → K) : Column D → K
  | .tuple _ slot => ∑ i, y^i.val * v (slot i)
  | .affine off _ terms => lift off + ∑ i, lift (terms i).1 * v (terms i).2

def emit (y : K) (v : D → Linear m) : Column D → Linear m
  | .tuple _ slot => total fun i => scale (y^i.val) (v (slot i))
  | .affine off _ terms => add (constant (lift off))
      (total fun i => scale (lift (terms i).1) (v (terms i).2))

theorem emitted (a g : Memory) (y : K) (v : D → Linear m) (col : Column D) :
    value a g (emit y v col) = compression y (fun i => value a g (v i)) col := by
  cases col <;> simp only [emit,compression,read_total,read_scale,read_add,read_constant]

def start (s : Setup) := WhirTopFraction.masks s + 20*slots s.keys + 28*(s.layers*slots s.keys)

structure Data (s : Setup) where
  shape : Shape (s.layers+1)
  bank : Bank shape.extra
  allocated : bank.off = start s
  logical : Req s.keys → ℕ
  fits : ∀ i, logical i ≤ 2^(s.layers+1)
  columns : Req s.keys → Column (Id bank)

variable (d : Data s) (i : Row s)
def req (i : Row s) : Req s.keys := ((finSigmaFinEquiv (n := requests s.keys)).symm i).1
def challenge := c.stage.draws (assignment s.keys i)
def firstBit (u : Fin 2) : Fin 4 := ⟨2*u.val,by omega⟩
def secondBit (u : Fin 2) : Fin 4 := ⟨2*u.val+1,by omega⟩

def fold (u : Fin 2) : Linear m :=
  add (scale (1-point c 0) (cell (last c i (firstBit u))))
      (scale (point c 0) (cell (last c i (secondBit u))))

def q := query d.shape (point c)
def sum (a : Memory) (u : Fin 2) :=
  (1-point c 0) * unmask a (last c i (firstBit u)) +
    point c 0 * unmask a (last c i (secondBit u))

def expected (v : Id d.bank → K) :=
  (challenge c i).2 + compression (challenge c i).1 v (d.columns (req i))

def active := ExtensionQuery.evaluate (s.layers+1) (point c)
  (fun t => if (FlatMatrixFold.index _ t).val < d.logical (req i) then 1 else 0)

def numerator : Linear m :=
  add (fold c i 0) (constant (-(NativePrefixMask.evaluatePrefix (point c) _ (d.fits (req i)))))

def denominator : Linear m :=
  add (add (fold c i 1) (constant (-(challenge c i).2)))
    (scale (-1) (emit (challenge c i).1 (fun r => pulled (source d.bank r) (q c d)) (d.columns (req i))))

def values (a : Memory) (r : Id d.bank) := scalar (source d.bank r) a (q c d)
variable (a g : Memory)

theorem folded (u : Fin 2) : value a g (fold c i u) = sum c i a u := by
  simp only [fold,read_add,read_scale,read_cell,sum]

theorem num (ok : value a g (numerator c d i) = 0) : sum c i a 0 = active c d i := by
  rw [numerator,read_add,folded,read_constant,NativePrefixMask.prefix_eq_evaluate,
    ← sub_eq_add_neg] at ok
  exact sub_eq_zero.mp ok

theorem den (ok : value a g (denominator c d i) = 0) :
    sum c i a 1 = expected c d i (values c d a) := by
  simp only [denominator,read_add,folded,read_constant,read_scale,emitted,read_pulled,neg_one_mul] at ok
  unfold expected values
  linear_combination ok

structure Valid : Prop where
  sources : WhirUsedSources.Valid d.bank (q c d) a
  num : ∀ r, sum c r a 0 = active c d r
  den : ∀ r, sum c r a 1 = expected c d r (values c d a)

def trueValues (tables : Digest → Table d.shape) (r : Id d.bank) :=
  mle d.shape (point c) (tables (d.bank.root r))

theorem authentic (tables : Digest → Table d.shape) (ok : Valid c d a)
    (auth : Opens d.shape (point c) d.bank a tables) :
    sum c i a 1 = expected c d i (trueValues c d tables) := by
  have eq : values c d a = trueValues c d tables :=
    funext (WhirUsedSources.recovered a d.shape (point c) d.bank tables ok.sources auth)
  rw [ok.den,eq]

theorem wrong_opening (tables : Digest → Table d.shape) (ok : Valid c d a)
    (bad : sum c i a 1 ≠ expected c d i (trueValues c d tables)) :
    ∃ r, WhirUsedSources.rep d.bank r = r ∧
      WhirPulled.clear (source d.bank r) a ≠ (q c d).query.fold (tables (d.bank.root r)) := by
  by_contra! no
  exact bad (authentic c d i a tables ok no)

abbrev Test := WhirUsedSources.Row d.bank ⊕ (Row s × Fin 2)
def size := WhirUsedSources.count d.bank + 2*slots s.keys
def offset : Test d → ℕ
  | .inl r => (WhirUsedSources.address d.bank r).val
  | .inr (r,u) => WhirUsedSources.count d.bank + 2*r.val + u.val

def equation : Test d → Linear m
  | .inl r => WhirUsedSources.row d.bank (q c d) r
  | .inr (r,u) => ![numerator c d r,denominator c d r] u

theorem small (t : Test d) : offset d t < size d := by
  rcases t with r|⟨r,u⟩
  · exact (WhirUsedSources.address d.bank r).isLt.trans_le (Nat.le_add_right _ _)
  · rw [offset,size]
    have h := r.isLt
    omega

theorem unique : Function.Injective (offset d) := by
  rintro (r|⟨r,u⟩) (v|⟨v,w⟩) h <;> simp only [offset] at h
  · exact congrArg Sum.inl (WhirUsedSources.injective d.bank (Fin.ext h))
  · have lt := (WhirUsedSources.address d.bank r).isLt
    omega
  · have lt := (WhirUsedSources.address d.bank v).isLt
    omega
  · exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

theorem verified (ok : ∀ t, value a g (equation c d t) = 0) : Valid c d a :=
  ⟨WhirUsedSources.valid _ _ a g (m := m) (fun r => ok (.inl r)),
    fun r => num c d r a g (ok (.inr (r,0))),
    fun r => den c d r a g (ok (.inr (r,1)))⟩

end
end FormalProof4FHE.HasteBoots.WhirGkrTerminal
