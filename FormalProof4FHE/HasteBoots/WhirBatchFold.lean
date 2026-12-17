module
public import FormalProof4FHE.HasteBoots.WhirSharedSumcheck

@[expose] public section
/-! Algebraic reduction for the experimental unmasked sparse BatchFold profile.
Each index of Fin m denotes a requested physical row occurrence. The same
committed row may occur at several stages. Challenges here are field elements,
not a claim about the concrete Fiat-Shamir distribution. -/
namespace FormalProof4FHE.HasteBoots.WhirBatchFold
open WhirSharedSumcheck (dot fold honest horner boolean horner_eq eval_fold endpoints difference)
open WhirAuxLinear (combine recover trap)
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {s m : ℕ}
abbrev Bank (F : Type) (s : ℕ) := Fin s → ℕ → F

/-- Packed block index first, coefficient inside the block second. Querying
the conceptual unpacked table needs no new commitment. -/
theorem unpack {b d : ℕ} (table : Fin (b*d) → F) (hi : Fin b → F) (lo : Fin d → F) :
    (∑ j, (hi (finProdFinEquiv.symm j).1 * lo (finProdFinEquiv.symm j).2) * table j) =
      ∑ i, hi i * ∑ k, lo k * table (finProdFinEquiv (i,k)) := by
  rw [← finProdFinEquiv.sum_comp
    (fun j : Fin (b*d) => (hi (finProdFinEquiv.symm j).1 *
      lo (finProdFinEquiv.symm j).2) * table j)]
  simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply, mul_sum, mul_assoc]

def mix (stage : Fin m → Fin s) (row : Bank F m) (ρ : F) : Bank F s :=
  fun k j => ∑ i, if stage i = k then ρ^i.val * row i j else 0

def total (n : ℕ) (a w : Bank F s) : F := ∑ k, dot n (a k) (w k)

theorem sparse (stage : Fin m → Fin s) (row : Bank F m) (w : Bank F s) (ρ : F) (n : ℕ) :
    total n (mix stage row ρ) w =
      combine (fun i => dot n (row i) (w (stage i))) ρ := by
  simp only [total, mix, dot, combine, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul, mul_assoc]

def step (a : Bank F s) (x : F) : Bank F s := fun i => fold (a i) x

theorem step_mix (stage : Fin m → Fin s) (row : Bank F m) (ρ x : F) :
    step (mix stage row ρ) x = mix stage (step row x) ρ := by
  funext k j
  simp only [step, mix, WhirSharedSumcheck.fold, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring

def poly (n : ℕ) (a w : Bank F s) : Fin 3 → F := ∑ k, honest n (a k) (w k)

theorem eval (n : ℕ) (a w : Bank F s) (x : F) :
    horner (poly n a w) x = total n (step a x) (step w x) := by
  unfold total step
  simp_rw [← eval_fold]
  simp only [poly, horner, Finset.sum_apply, mul_sum, ← sum_add_distrib]

theorem endpoint (n : ℕ) (a w : Bank F s) :
    boolean (poly n a w) = total (2*n) a w := by
  unfold total
  simp_rw [← endpoints]
  simp only [poly, boolean, Finset.sum_apply, sum_add_distrib]

def decode (σ c d : F) : Fin 3 → F := ![c, σ-c-c-d, d]

theorem decode_sum (σ c d : F) : boolean (decode σ c d) = σ := by
  simp [boolean, decode]
  ring

theorem compress (p : Fin 3 → F) : decode (boolean p) (p 0) (p 2) = p := by
  funext i
  fin_cases i <;> simp [boolean, decode]
  ring

/-- A point lists challenges in low-bit-first order. -/
def bind : List F → Bank F s → Bank F s
  | [], a => a
  | x :: xs, a => bind xs (step a x)

theorem bind_mix (stage : Fin m → Fin s) (row : Bank F m) (ρ : F) (xs : List F) :
    bind xs (mix stage row ρ) = mix stage (bind xs row) ρ := by
  induction xs generalizing row with
  | nil => rfl
  | cons x xs ih => rw [bind, bind, step_mix, ih]

/-- Replay any sequence of compressed rounds. At the common point the
underlying LiftWHIR opening must establish the row evaluations. -/
def accepts (a w : Bank F s) (σ : F) : List (F × F × F) → Prop
  | [] => σ = total 1 a w
  | (c,d,x) :: rest =>
    accepts (step a x) (step w x) (horner (decode σ c d) x) rest

def produce (a w : Bank F s) : List F → List (F × F × F)
  | [] => []
  | x :: xs =>
    let p := poly (2^xs.length) a w
    (p 0, p 2, x) :: produce (step a x) (step w x) xs

theorem completeness (a w : Bank F s) (xs : List F) :
    accepts a w (total (2^xs.length) a w) (produce a w xs) := by
  induction xs generalizing a w with
  | nil => simp [produce, accepts]
  | cons x xs ih =>
    rw [produce, accepts, List.length_cons, pow_succ', ← endpoint, compress, eval]
    exact ih _ _

def replay (σ : F) : List (F × F × F) → F
  | [] => σ
  | (c,d,x) :: rest => replay (horner (decode σ c d) x) rest

theorem terminal (stage : Fin m → Fin s) (row : Bank F m) (w : Bank F s)
    (σ ρ : F) (log : List (F × F × F)) :
    accepts (mix stage row ρ) w σ log ↔
      replay σ log = ∑ k, (mix stage (bind (log.map (·.2.2)) row) ρ k 0) *
          bind (log.map (·.2.2)) w k 0 := by
  induction log generalizing row w σ with
  | nil => simp [replay, accepts, total, dot, bind]
  | cons msg rest ih =>
    obtain ⟨c,d,x⟩ := msg
    simp only [accepts, step_mix, ih, replay, List.map_cons, bind]

def clean (a w : Bank F s) (σ : F) : List (F × F × F) → Prop
  | [] => True
  | (c,d,x) :: rest =>
    ¬ trap (poly (2^rest.length) a w - decode σ c d) x ∧
    clean (step a x) (step w x) (horner (decode σ c d) x) rest

theorem backward (a w : Bank F s) (σ : F) (log : List (F × F × F))
    (good : clean a w σ log) (ok : accepts a w σ log) :
    total (2^log.length) a w = σ := by
  induction log generalizing a w σ with
  | nil => simpa [accepts] using ok.symm
  | cons msg rest ih =>
    obtain ⟨c,d,x⟩ := msg
    rw [clean] at good
    rw [accepts] at ok
    have eq := ih _ _ _ good.2 ok
    have zero : combine (poly (2^rest.length) a w - decode σ c d) x = 0 := by
      rw [difference, ← horner_eq, ← horner_eq, eval, eq, sub_self]
    have same := sub_eq_zero.mp (funext (recover _ _ good.1 zero))
    rw [List.length_cons, pow_succ', ← endpoint, same, decode_sum]

theorem unbatch (stage : Fin m → Fin s) (row : Bank F m) (w : Bank F s)
    (claims : Fin m → F) (ρ : F) (log : List (F × F × F))
    (rows : ¬ trap ((fun i => dot (2^log.length) (row i) (w (stage i))) - claims) ρ)
    (good : clean (mix stage row ρ) w (combine claims ρ) log)
    (ok : accepts (mix stage row ρ) w (combine claims ρ) log) :
    ∀ i, dot (2^log.length) (row i) (w (stage i)) = claims i := by
  have eq := backward _ _ _ _ good ok
  rw [sparse] at eq
  have zero := sub_eq_zero.mpr eq
  rw [← difference] at zero
  exact fun i => sub_eq_zero.mp (recover _ _ rows zero i)

/-- For a fixed transcript prefix, at most two challenges conceal a
quadratic discrepancy. A ROM theorem must also price adaptive prefixes. -/
theorem round_roots [Fintype F] (p q : Fin 3 → F) :
    (univ.filter (trap (p-q))).card ≤ 2 :=
  WhirAuxLinear.count (n := 2) (p-q)

/-- The first row occurrence has exponent zero. -/
theorem row_roots [Fintype F] (values claims : Fin (m+1) → F) :
    (univ.filter (trap (values-claims))).card ≤ m :=
  WhirAuxLinear.count (values-claims)

end
end FormalProof4FHE.HasteBoots.WhirBatchFold
