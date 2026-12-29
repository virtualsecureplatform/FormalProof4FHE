module
public import FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity
public import FormalProof4FHE.HasteBoots.WhirBatchFold

@[expose] public section
/-!
# Sparse BatchFold with a checked terminal equation

The list of occurrences, their row addresses, the claimed lanes and the query
weights are fixed before γ. Each occurrence selects one physical row. Several
occurrences may select the same row, including at different stages. A single
opening vector covers the distinct physical rows.

Indices of the q * width coefficients run in query order with the lane varying
fastest. Shorter stages use zero weights and zero claims for padding. Challenges
in this experiment are independent uniform field draws.
-/
namespace FormalProof4FHE.HasteBoots.HayateBatchFold

open WhirBatchFold (Bank bind mix step total poly decode)
open WhirSharedSumcheck (dot horner)
open WhirAuxLinear (combine)
open Protocol16VirtualAndQromSecurity (batchFoldNext batchFoldPlay batchFold_acceptance_error)
open Protocol15BatchSecurity (epsBatchFoldSparse)
open WhirSoundness (epsBatch)
open scoped Classical
noncomputable section

variable {E : Type} [Field E] {s m r q width : ℕ}

/-- The public requests do not contain the hidden source rows. -/
structure Requests (E : Type) (s m r q width : ℕ) where
  stage : Fin m → Fin s
  addr : Fin m → Fin r
  weights : Fin (q * width) → Bank E s
  claims : Fin m → Fin (q * width) → E

namespace Requests

variable (req : Requests E s m r q width)

def values (rows : Bank E r) (d : ℕ) (i : Fin m) (j : Fin (q * width)) : E :=
  dot (2 ^ d) (rows (req.addr i)) (req.weights j (req.stage i))

def compressed (γ : E) : Bank E s :=
  fun k x => combine (fun j => req.weights j k x) γ

def target (γ ρ : E) : E :=
  combine (fun i => combine (req.claims i) γ) ρ

def mixed (rows : Bank E r) (ρ : E) : Bank E s :=
  mix req.stage (fun i => rows (req.addr i)) ρ

def truth (rows : Bank E r) (d : ℕ) (γ ρ : E) : E :=
  total (2 ^ d) (req.mixed rows ρ) (req.compressed γ)

theorem compressed_dot (rows : Bank E r) (d : ℕ) (γ : E) (i : Fin m) :
    dot (2 ^ d) (rows (req.addr i)) (req.compressed γ (req.stage i)) =
      combine (req.values rows d i) γ := by
  simp only [dot, compressed, combine, values, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Reverse Horner evaluation within each row followed by forward powers of ρ
    gives exactly the double power compression of the residual matrix. -/
theorem initial_difference (rows : Bank E r) (d : ℕ) (γ ρ : E) :
    (∑ i, (∑ j, (req.claims i j - req.values rows d i j) * γ ^ j.val) * ρ ^ i.val) +
      req.truth rows d γ ρ = req.target γ ρ := by
  unfold truth mixed target
  rw [WhirBatchFold.sparse]
  simp_rw [req.compressed_dot rows d]
  simp only [combine, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The verifier recomputes the folded weights. Only the vector of row
    evaluations is provided by the prover. -/
def terminal (γ ρ : E) (xs : List E) (v : Fin r → E) : E :=
  ∑ k, (∑ i, if req.stage i = k then ρ ^ i.val * v (req.addr i) else 0) *
    bind xs (req.compressed γ) k 0

private theorem bind_select (rows : Bank E r) (xs : List E) :
    bind xs (fun i => rows (req.addr i)) = fun i => bind xs rows (req.addr i) := by
  induction xs generalizing rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [WhirBatchFold.bind]
    exact ih (step rows x)

theorem terminal_true (rows : Bank E r) (γ ρ : E) (xs : List E) :
    req.terminal γ ρ xs (fun j => bind xs rows j 0) =
      total 1 (bind xs (req.mixed rows ρ)) (bind xs (req.compressed γ)) := by
  unfold mixed
  rw [WhirBatchFold.bind_mix, req.bind_select]
  simp [total, dot, mix, terminal]

end Requests

theorem bind_snoc (a : Bank E s) (xs : List E) (x : E) :
    bind (xs ++ [x]) a = step (bind xs a) x := by
  induction xs generalizing a with
  | nil => rfl
  | cons y xs ih => exact ih (step a y)

theorem next_horner (σ c e x : E) :
    batchFoldNext σ (c, e) x = horner (decode σ c e) x := by
  simp [batchFoldNext, horner, decode]
  ring

theorem next_true (a w : Bank E s) (n : ℕ) (x : E) :
    let p := poly (2 ^ n) a w
    batchFoldNext (total (2 ^ (n+1)) a w) (p 0, p 2) x =
      total (2 ^ n) (step a x) (step w x) := by
  dsimp only
  rw [next_horner, pow_succ', ← WhirBatchFold.endpoint, WhirBatchFold.compress,
    WhirBatchFold.eval]

/-- The prover can choose each message using γ, ρ and all prior round
    challenges (listed in chronological order). The final opening proof may
    depend on the last challenge too. Its check is a conditional probability. -/
structure Strategy (E : Type) (r : ℕ) where
  send : E → E → List E → E × E
  opened : E → E → List E → Fin r → E
  check : E → E → List E → ℚ
  prob : ∀ γ ρ xs, 0 ≤ check γ ρ xs ∧ check γ ρ xs ≤ 1

namespace Requests

variable (req : Requests E s m r q width) (p : Strategy E r)

/-- The public verifier uses no hidden rows and no honest polynomial oracle. -/
def finalCheck (γ ρ : E) (xs : List E) (σ : E) : ℚ :=
  if σ = req.terminal γ ρ xs (p.opened γ ρ xs) then p.check γ ρ xs else 0

def rounds [Fintype E] (γ ρ : E) : ℕ → List E → E → ℚ
  | 0, xs, σ => req.finalCheck p γ ρ xs σ
  | n+1, xs, σ =>
    (∑ x : E, rounds γ ρ n (xs ++ [x]) (batchFoldNext σ (p.send γ ρ xs) x)) /
      Fintype.card E

def acceptance [Fintype E] (d : ℕ) : ℚ :=
  (∑ γ, (∑ ρ, req.rounds p γ ρ d [] (req.target γ ρ)) / Fintype.card E) /
    Fintype.card E

/-- The sole binding hypothesis concerns the vector of physical row values at
    the actual challenge point. A failure bound is needed only at depth d. -/
def Binding (p : Strategy E r) (rows : Bank E r) (d : ℕ) (η : ℚ) : Prop :=
  ∀ γ ρ xs, xs.length = d →
    p.opened γ ρ xs ≠ (fun j => bind xs rows j 0) → p.check γ ρ xs ≤ η

/-- If the final equation holds with a wrong sum, the verifier must have used
    an incorrect opening vector. No independence of row errors is assumed. -/
theorem final_error (rows : Bank E r) {d : ℕ} {η : ℚ} (hη : 0 ≤ η)
    (hb : Binding p rows d η) (γ ρ : E) (xs : List E) (hd : xs.length = d)
    (a : E) (wrong : a ≠ total 1 (bind xs (req.mixed rows ρ)) (bind xs (req.compressed γ))) :
    req.finalCheck p γ ρ xs a ≤ η := by
  unfold finalCheck
  split
  · rename_i eq
    apply hb γ ρ xs hd
    intro valid
    rw [valid, req.terminal_true] at eq
    exact wrong eq
  · exact hη

private def sent (p : Strategy E r) (h : List E) : E × E :=
  match h.reverse with
  | γ :: ρ :: xs => p.send γ ρ xs
  | _ => (0, 0)

private def honest (rows : Bank E r) (d : ℕ) (h : List E) : E × E :=
  match h.reverse with
  | γ :: ρ :: xs =>
      let f := poly (2 ^ (d - xs.length - 1)) (bind xs (req.mixed rows ρ))
        (bind xs (req.compressed γ))
      (f 0, f 2)
  | _ => (0, 0)

/-- An analysis-only check on the shadow sum b. The replay lemma below erases
    both the check and the shadow sum from the public experiment. -/
private def guarded (rows : Bank E r) (d : ℕ) (h : List E) (a b : E) : ℚ :=
  match h.reverse with
  | γ :: ρ :: xs =>
      if xs.length = d ∧ b = total 1 (bind xs (req.mixed rows ρ))
          (bind xs (req.compressed γ))
      then req.finalCheck p γ ρ xs a else 0
  | _ => 0

private theorem guarded_one (rows : Bank E r) (d : ℕ) (h : List E) (a b : E) :
    req.guarded p rows d h a b ≤ 1 := by
  unfold guarded
  split
  · rename_i γ ρ xs _
    split
    · unfold finalCheck
      split
      · exact (p.prob γ ρ xs).2
      · norm_num
    · norm_num
  · norm_num

private theorem guarded_error (rows : Bank E r) {d : ℕ} {η : ℚ} (hη : 0 ≤ η)
    (hb : Binding p rows d η) (h : List E) (a b : E) (hne : a ≠ b) :
    req.guarded p rows d h a b ≤ η := by
  unfold guarded
  split
  · rename_i γ ρ xs _
    split
    · rename_i valid
      exact req.final_error p rows hη hb γ ρ xs valid.1 a (valid.2 ▸ hne)
    · exact hη
  · exact hη

private theorem play_eq [Fintype E] (rows : Bank E r) (γ ρ : E) (d n : ℕ)
    (xs : List E) (hd : xs.length + n = d) (a : E) :
    batchFoldPlay (sent p) (req.honest rows d) (req.guarded p rows d)
      n (γ :: ρ :: xs).reverse a
      (total (2 ^ n) (bind xs (req.mixed rows ρ)) (bind xs (req.compressed γ))) =
      req.rounds p γ ρ n xs a := by
  induction n generalizing xs a with
  | zero =>
    simp [batchFoldPlay, guarded, rounds, show xs.length = d by omega]
  | succ n ih =>
    rw [batchFoldPlay, rounds]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    have size : d - xs.length - 1 = n := by omega
    have next := ih (xs ++ [x]) (by simp; omega) (batchFoldNext a (p.send γ ρ xs) x)
    rw [bind_snoc, bind_snoc] at next
    have rev : (γ :: ρ :: (xs ++ [x])).reverse = x :: (γ :: ρ :: xs).reverse := by simp
    rw [rev] at next
    simp only [sent, honest, List.reverse_reverse, size, next_true]
    exact next

/-- Adaptive soundness for the row and weight verifier, including the terminal
    equality and a single joint opening. All claimed lane values must be fixed
    before the first challenge. -/
theorem sound [Fintype E] (rows : Bank E r) (d : ℕ)
    (bad : req.claims ≠ req.values rows d) {η : ℚ} (hη : 0 ≤ η)
    (hb : Binding p rows d η) :
    req.acceptance p d ≤
      epsBatch q width (Fintype.card E) + epsBatchFoldSparse m d (Fintype.card E) + η := by
  have diff : ∃ i j, req.claims i j - req.values rows d i j ≠ 0 := by
    by_contra! h
    exact bad (funext fun i => funext fun j => sub_eq_zero.mp (h i j))
  have bound := batchFold_acceptance_error
    (fun i j => req.claims i j - req.values rows d i j) diff
    (sent p) (req.honest rows d) (req.guarded p rows d)
    (req.guarded_one p rows d) hη (req.guarded_error p rows hη hb) (req.truth rows d) d
  refine le_trans (le_of_eq ?_) bound
  unfold acceptance
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro γ _
  congr 1
  apply Finset.sum_congr rfl
  intro ρ _
  rw [req.initial_difference]
  exact (req.play_eq p rows γ ρ d d [] (by simp) (req.target γ ρ)).symm

end Requests
end
end FormalProof4FHE.HasteBoots.HayateBatchFold
