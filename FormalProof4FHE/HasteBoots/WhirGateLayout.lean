module
public import FormalProof4FHE.HasteBoots.WhirLedgerTransfer

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGateLayout
open WhirGoldFour (K)
open WhirStageWeights WhirAuxLinear WhirOtp Finset
noncomputable section

structure Expr where
  constant : K
  terms : Terms

structure Gate where
  a : Expr
  b : Expr
  offset : ℕ

structure Circuit (n m k : ℕ) where
  equations : Fin n → Equation
  gates : Fin (m+1) → Gate
  gm : ℕ
  padded : m+1 ≤ 2^k
  capacity : 2^k * 4 ≤ usable
  allocation : gm + (1+3*k)*4 ≤ usable
  aux : ∀ i, Fits usable (equations i).aux
  gate : ∀ i, Fits ((m+1)*4) (equations i).gate
  a : ∀ i, Fits usable (gates i).a.terms
  b : ∀ i, Fits usable (gates i).b.terms
  mask : ∀ i, (gates i).offset + 4 ≤ usable

structure Round (k : ℕ) where
  y : K
  sent : Fin 4 → K
  initial : K
  current : K
  rho : K
  r : Fin k → K
  z : Fin k → K

variable {n m k d : ℕ} (c : Circuit n m k) (t : Round k)

theorem rounds (h : 2^k * 4 ≤ usable) : k ≤ 12 := by
  rw [(layout 0).1] at h
  by_contra! lt
  have ge : 8192 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ k by omega)
  omega

def eqTable (z : Fin k → K) (j : ℕ) :=
  ∏ i, if j.testBit i.val then z i else 1 - z i

def ew (z : Fin k → K) (j : Fin (1+3*k)) : K :=
  if h : j.val = 0 then 1 else z ⟨(j.val-1)/3,by omega⟩ ^ ((j.val-1)%3+1)

def sw (j : Fin (1+3*k)) : K :=
  if j.val = 0 then 2^k else 2^(k-1)

def weighted (w : Fin d → K) (xs : Fin d → Terms) :=
  joined fun j => scaled (w j) (xs j)

theorem fits (w : Fin d → K) (xs : Fin d → Terms) (h : ∀ i, Fits usable (xs i)) :
    Fits usable (weighted w xs) := fits_joined fun j => fits_scaled _ (h j)

theorem value (a : Memory) (w : Fin d → K) (xs : Fin d → Terms) :
    eval a (weighted w xs) = ∑ j, w j * eval a (xs j) := by
  simp only [weighted,eval_joined,eval_scaled]

def coeffs (off : ℕ) (j : Fin d) := block (off + j.val*4)

theorem fits_coeffs {off : ℕ} (h : off+d*4 ≤ usable) (j : Fin d) :
    Fits usable (coeffs off j) := fits_block (by omega)

def book : Book n := ⟨c.equations,(c.gates (Fin.last m)).offset,m*4⟩

def terminal : End :=
  let w := fun j : Fin (m+1) => eqTable t.z j.val
  ⟨t.y,∑ j, w j * (c.gates j).a.constant,∑ j, w j * (c.gates j).b.constant,
    ![weighted w (fun j => (c.gates j).a.terms),weighted w (fun j => (c.gates j).b.terms),
      weighted w (fun j => block (c.gates j).offset),weighted (ew t.z) (coeffs c.gm),
      weighted (sw (k := k)) (coeffs c.gm)],
    weighted (fun j : Fin (2^k) => eqTable t.z j.val) (coeffs 0),
    t.sent,t.initial,t.current,t.rho,∏ i, ((1-t.r i)*(1-t.z i)+t.r i*t.z i)⟩

theorem valid : Valid (book c) (terminal c t) := by
  have cap := c.capacity
  have le := c.padded
  refine ⟨c.aux,fun i => fits_le (by omega) (c.gate i),c.mask _,?_,?_,?_⟩
  · change m*4+4 ≤ usable
    omega
  · intro j
    fin_cases j
    · exact fits _ _ c.a
    · exact fits _ _ c.b
    · exact fits _ _ (fun i => fits_block (c.mask i))
    · exact fits _ _ (fits_coeffs c.allocation)
    · exact fits _ _ (fits_coeffs c.allocation)
  · exact fits _ _ (fits_coeffs (by simpa using cap : 0 + 2^k * 4 ≤ usable))

theorem pad_check {a g : Memory} {b : Book n}
    (ok : ∀ i, (b.equations i).value a g = 0)
    {s l : ℕ} (off : ℕ) (beta : K) (xs : ℕ → Fin s → Terms) (v : Fin l → K) (rhs : K)
    (registered : ∃ i, b.equations i = otp (wire off beta xs v) rhs) :
    Check a (wire off beta xs v) rhs ∧
      rhs = pad a off + ∑ i, v i * rowPad a beta xs i.val := by
  obtain ⟨i,hi⟩ := registered
  have h := ok i
  rw [hi,otp_value,recorded] at h
  exact ⟨h,(check_iff _ _ _ _ _ _).mp h⟩

def atPoint (z : Fin k → K) (x : Fin d → K) :=
  ∑ j, eqTable z j.val * x j

def affine (a : Memory) (x : Expr) := x.constant + eval a x.terms

def maskValue (a : Memory) (off : ℕ) (w : Fin d → K) :=
  ∑ j, w j * pad a (off+j.val*4)

theorem concrete (a g : Memory) (ok : ((terminal c t).bind a g).Consistent) :
    let A := atPoint t.z (fun i => affine a (c.gates i).a)
    let B := atPoint t.z (fun i => affine a (c.gates i).b)
    let C := atPoint t.z (fun i : Fin (2^k) => pad g (0+i.val*4))
    let M := atPoint t.z (fun i => pad a (c.gates i).offset)
    t.sent 0 = A ∧ t.sent 1 = B ∧ t.sent 2 = C ∧ t.sent 3 = M ∧
    t.initial = t.rho * maskValue a c.gm (sw (k := k)) ∧
    t.current = (∏ i, ((1-t.r i)*(1-t.z i)+t.r i*t.z i)) * (A*B-(C-M)) +
      t.rho * maskValue a c.gm (ew t.z) := by
  simp only [Terminal.Consistent,End.bind,terminal,Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀ a b c d e : Terms, ![a,b,c,d,e] 2 = c from fun _ _ _ _ _ => rfl,
    show ∀ a b c d e : Terms, ![a,b,c,d,e] 3 = d from fun _ _ _ _ _ => rfl,
    show ∀ a b c d e : Terms, ![a,b,c,d,e] 4 = e from fun _ _ _ _ _ => rfl,value,coeffs,eval_block,atPoint,affine,mul_add,sum_add_distrib,
    maskValue] at ok ⊢
  exact ok

end
end FormalProof4FHE.HasteBoots.WhirGateLayout
