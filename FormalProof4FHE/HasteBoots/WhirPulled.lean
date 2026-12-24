module
public import FormalProof4FHE.HasteBoots.WhirGkrLink
public import FormalProof4FHE.HasteBoots.NativePrefixMask

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPulled
open WhirGoldFour (K basis)
open NativeFields (Goldilocks)
open WhirOtp (Memory eval)
open WhirStageWeights (usable)
open WhirAuxBuilder (Linear value zeroTerms total scale read_total read_scale)
open ExtensionQuery (Broadcast)
open PaddedExtension (decode Padded)
noncomputable section

abbrev Lane (p : ℕ) := Fin (4+p)
abbrev Vector (p : ℕ) := Lane p → Goldilocks
abbrev Query (p h : ℕ) := Broadcast Goldilocks (4+p) h

structure Source (p : ℕ) where
  masked : Vector p
  off : ℕ
  fits : off + (4+p) ≤ usable

variable {p m h : ℕ} (x : Source p) (a g : Memory)
def clear : Vector p := fun i => x.masked i - a (x.off+i.val)

abbrev lift := algebraMap Goldilocks K

def base (i : Lane p) : Linear m :=
  ⟨⟨lift (x.masked i),[(x.off+i.val,-1)],[]⟩,by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    change x.off+i.val < usable
    have fit := x.fits
    have lt := i.isLt
    omega,zeroTerms _⟩

theorem read_base (i : Lane p) : value a g (base (m := m) x i) = lift (clear x a i) := by
  simp only [value,base,WhirAuxLinear.Equation.value,eval,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,clear,map_sub,Algebra.smul_def,mul_neg,mul_one]
  exact (sub_eq_add_neg _ _).symm

variable (q : Query p h)
def projected (i : Lane p) : Linear m :=
  match q.post with
  | none => base x i
  | some mat => total fun col => scale (lift (mat i col)) (base x col)

theorem read_projected (i : Lane p) :
    value a g (projected (m := m) x q i) = lift (q.finish (clear x a) i) := by
  unfold projected Broadcast.finish
  cases q.post with
  | none => exact read_base x a g i
  | some mat =>
    simp only [read_total,read_scale,read_base,Matrix.mulVec,dotProduct,map_sum,map_mul]

/-- In the constant-table case Rust collects the basis coefficients per column. -/
def pulled : Linear m :=
  match q.post with
  | none => total fun i : Fin 4 => scale (basis i) (base x (i.castAdd p))
  | some mat => total fun col =>
      scale (∑ i : Fin 4, lift (mat (i.castAdd p) col) * basis i) (base x col)

def scalar := decode basis (q.finish (clear x a))

theorem read_pulled :
    value a g (pulled (m := m) x q) = scalar x a q := by
  rw [scalar,PaddedExtension.decode_sum]
  unfold pulled Broadcast.finish
  cases q.post with
  | none =>
    simp only [read_total,read_scale,read_base,Algebra.smul_def,lift,mul_comm]
  | some mat =>
    simp only [read_total,read_scale,read_base,Algebra.smul_def,lift,Matrix.mulVec,dotProduct,
      map_sum,map_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem padding (ok : ∀ i : Fin p, value a g (projected (m := m) x q (Fin.natAdd 4 i)) = 0) :
    Padded (d := 4) (padding := p) (q.finish (clear x a)) := by
  intro i
  have zero := ok i
  rw [read_projected] at zero
  exact lift.injective (zero.trans (map_zero lift).symm)

theorem same (y : Source p)
    (ok : ∀ i, value a g (WhirAuxBuilder.add (base (m := m) x i)
      (scale (-1) (base y i))) = 0) : clear x a = clear y a := by
  funext i
  have zero := ok i
  rw [WhirAuxBuilder.read_add,read_scale,read_base,read_base,neg_one_mul,← sub_eq_add_neg] at zero
  exact lift.injective (sub_eq_zero.mp zero)


theorem projection (ok : ∀ i : Fin p, value a g (projected (m := m) x q (Fin.natAdd 4 i)) = 0) :
    PaddedExtension.encode basis (value a g (pulled (m := m) x q)) = q.finish (clear x a) := by
  rw [read_pulled,scalar]
  exact (PaddedExtension.encode_decode_iff _ _).mpr (padding x a g q ok)

structure Shape (n : ℕ) where
  bits : ℕ
  extra : ℕ
  vars : ℕ
  width : 4 + extra = 2^bits
  size : vars + bits = n

open ExtensionQuery (scalarQuery nativeLanes laneWeights)
variable {n : ℕ} (s : Shape n) (point : Fin n → K)

def low (i : Fin s.bits) := point ⟨i.val,by have := s.size; omega⟩
def high (i : Fin s.vars) := point ⟨s.bits+i.val,by have := s.size; omega⟩
def query : Query s.extra s.vars :=
  scalarQuery basis (laneWeights (nativeLanes s.width) (low s point)) s.vars (high s point)

abbrev Table := MatrixFold.Cube s.vars → Vector s.extra

def mle (t : Table s) :=
  ∑ row, PackedEqualityCube.weight (high s point) row *
    ∑ lane, PackedEqualityCube.weight (low s point) (nativeLanes s.width lane) * lift (t row lane)

theorem opening (t : Table s) (v : Source s.extra)
    (ok : clear v a = (query s point).query.fold t) :
    scalar v a (query s point) = mle s point t := by
  rw [scalar,ok,← Broadcast.evaluate,query,ExtensionQuery.scalar_evaluate_tensor,
    PaddedExtension.decode_encode]
  rfl
end
end FormalProof4FHE.HasteBoots.WhirPulled
