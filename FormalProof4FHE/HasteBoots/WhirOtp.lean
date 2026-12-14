module
public import FormalProof4FHE.HasteBoots.WhirLiftBatch

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirOtp
open WhirGoldFour (K basis)
open NativeFields (Goldilocks)
open Finset
noncomputable section

abbrev Term := ℕ × K
abbrev Memory := ℕ → Goldilocks
abbrev Terms := List Term

def eval (mem : Memory) (ts : Terms) := (ts.map fun e => mem e.1 • e.2).sum

def scaled (z : K) (ts : Terms) : Terms := ts.map fun e => (e.1,z*e.2)

theorem eval_scaled (mem : Memory) (ts : Terms) (z : K) :
    eval mem (scaled z ts) = z * eval mem ts := by
  induction ts with
  | nil => simp [eval,scaled]
  | cons term ts ih =>
    simp only [eval,scaled,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add,mul_smul_comm]

variable {s m : ℕ}
def block (off : ℕ) : Terms := List.ofFn (fun i : Fin 4 => (off+i.val,basis i))

def pad (mem : Memory) (off : ℕ) :=
  basis.equivFun.symm (fun i => mem (off+i.val))

theorem eval_block (mem : Memory) (off : ℕ) : eval mem (block off) = pad mem off := by
  unfold eval block pad
  rw [List.map_ofFn,List.sum_ofFn,Module.Basis.equivFun_symm_apply]
  rfl

def joined (ts : Fin s → Terms) : Terms := (List.ofFn ts).flatten

theorem eval_joined (mem : Memory) (ts : Fin s → Terms) :
    eval mem (joined ts) = ∑ i, eval mem (ts i) := by
  unfold eval joined
  rw [List.map_flatten,List.sum_flatten,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  rfl

/-- Lists keep duplicate offsets, including repeated references to
a queried OTP. The row index is the flattened physical row cursor. -/
def wire (off : ℕ) (beta : K) (terms : ℕ → Fin s → Terms) (t : Fin m → K) :=
  block off ++ joined (fun i => joined (fun j => scaled (t i * beta^j.val) (terms i.val j)))

def rowPad (mem : Memory) (beta : K) (terms : ℕ → Fin s → Terms) (i : ℕ) :=
  ∑ j, beta^j.val * eval mem (terms i j)

theorem eval_wire (mem : Memory) (off : ℕ) (beta : K)
    (terms : ℕ → Fin s → Terms) (t : Fin m → K) :
    eval mem (wire off beta terms t) =
      pad mem off + ∑ i, t i * rowPad mem beta terms i.val := by
  have append (l r : Terms) : eval mem (l ++ r) = eval mem l + eval mem r := by
    simp [eval]
  rw [wire,append,eval_block,eval_joined]
  simp only [eval_joined,eval_scaled,rowPad,mul_sum,mul_assoc]

/-- Base-field coordinates of the deferred linear check. -/
def Check (mem : Memory) (ts : Terms) (rhs : K) :=
  ∀ i : Fin 4, (ts.map fun e => mem e.1 * basis.equivFun e.2 i).sum = basis.equivFun rhs i

theorem coordinates (mem : Memory) (ts : Terms) (i : Fin 4) :
    basis.equivFun (eval mem ts) i =
      (ts.map fun e => mem e.1 * basis.equivFun e.2 i).sum := by
  induction ts with
  | nil => simp [eval]
  | cons term ts ih =>
    simp only [eval,List.map_cons,List.sum_cons,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul] at ih ⊢
    rw [ih]

/-- Algebraic value of the expression recorded by add_blinded_linear_check. -/
def residual (mem : Memory) (ts : Terms) (rhs : K) :=
  -basis.equivFun.symm (basis.equivFun rhs) +
    (ts.map fun e => mem e.1 • basis.equivFun.symm (basis.equivFun e.2)).sum

theorem recorded (mem : Memory) (ts : Terms) (rhs : K) :
    residual mem ts rhs = 0 ↔ Check mem ts rhs := by
  simp only [residual,LinearEquiv.symm_apply_apply,neg_add_eq_zero]
  change rhs = eval mem ts ↔ _
  rw [← basis.equivFun.injective.eq_iff,funext_iff]
  simp only [Check,coordinates,eq_comm]

theorem check_iff (mem : Memory) (off : ℕ) (beta : K)
    (terms : ℕ → Fin s → Terms) (t : Fin m → K) (otp : K) :
    Check mem (wire off beta terms t) otp ↔
      otp = pad mem off + ∑ i, t i * rowPad mem beta terms i.val := by
  rw [← eval_wire,← basis.equivFun.injective.eq_iff,funext_iff]
  simp only [Check,coordinates,eq_comm]


open WhirLiftBatch WhirGamma WhirSharedMachine WhirClassicalRounds
open WhirRowSearch InputIndexedOracle WhirAgreement
open NativeRootMessage (Digest)

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (profile : Digest) (L q : ℕ) {b d j : ℕ} {agr : ℚ}

/-- The four base-field equations discharge the aggregate OTP condition
for the masked transition to the first sumcheck. -/
theorem authenticated (c : Certificate (2^b) (2^d+j) agr) (bits : b ≤ 20)
    (limit : c.B ≤ 21) (ok : WhirOrdinary.Checked c)
    (root : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : root^(2^(b+shift-1)) = -1)
    (m : ℕ) (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
    (init : Input → Row (2^b)) (rows : Input → ℕ → Row (2^b))
    (mem : Input → Memory) (off : Input → ℕ) (beta : Input → K)
    (terms : Input → ℕ → Fin s → Terms) :
    let xs := WhirDomain.points b root shift
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^183) ∧
      ∀ u ∉ exc, ∀ (pre last suffix post final : Input) (t : Fin m → K) (g h otp : K),
        pre.length = L →
        chain profile multiLabel (shared u) (history step q start u).2 last m pre t →
        completed profile firstTag (last ++ suffix) post g (shared u) (history step q start u).2 →
        completed profile secondTag post final h (shared u) (history step q start u).2 →
        let v := fun i : Fin m => rows pre i.val
        let good := valid d (2^d+j) c.A xs (w pre) (alpha pre)
        (¬ good (unblind (init pre) (pad (mem pre) (off pre))) ∨ ∃ i, ¬ good (unblind (v i) (rowPad (mem pre) (beta pre) (terms pre) i.val))) →
        residual (mem pre) (wire (off pre) (beta pre) (terms pre) t) otp = 0 →
          ¬ inner d j c.A xs (w pre) (alpha pre) (unblind (init pre + mix v t) otp) g h := by
  intro xs
  obtain ⟨exc,sz,result⟩ := blinded step start profile L q c bits limit ok root shift pos half
    m w alpha init rows (fun pre => pad (mem pre) (off pre))
    (fun pre => rowPad (mem pre) (beta pre) (terms pre))
  refine ⟨exc,sz,?_⟩
  intro u out pre last suffix post final t g h otp len runs d1 d2 v good bad check
  exact (result u out pre last suffix post final t g h otp len runs d1 d2 bad).resolve_left
    (not_not.mpr ((check_iff _ _ _ _ _ _).mp ((recorded _ _ _).mp check)))

end
end FormalProof4FHE.HasteBoots.WhirOtp
