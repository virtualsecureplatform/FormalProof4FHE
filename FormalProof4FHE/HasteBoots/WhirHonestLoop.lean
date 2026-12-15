module
public import FormalProof4FHE.HasteBoots.WhirHonestWire
public import FormalProof4FHE.HasteBoots.WhirHonestStatement

@[expose] public section
/-! Generate a challenge vector one draw at a time. A causal family of
frames may use earlier answers. Replaying its completed frames through
the verifier consumes exactly the same observations, in the same order. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLoop
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGateCubic (Vec)
open WhirSharedMachine (shared)
open WhirForkExecution (Check Step Series next scalar guard prior loop)
open scoped Classical
noncomputable section

variable {A B : Type} {w : World} {xs ys : List Observation}

def Run (w : World) (p : Check A) (a : A) (xs : List Observation) :=
  (OracleProgram.run p (shared w)).run = (some a,xs)

theorem pure_run (w : World) (x : A) : Run w (.pure (some x)) x [] := rfl

theorem join {p : Check A} {f : A → Check B} {a : A} {b : B}
    (left : Run w p a xs) (right : Run w (f a) b ys) :
    Run w (next p f) b (xs ++ ys) := by
  unfold Run at *
  rw [next,OracleProgram.run_bind,ObservationReplay.run_bind,left]
  simp only [right]

theorem parts {p : Check A} {f : A → Check B} {b : B}
    (h : Run w (next p f) b xs) :
    ∃ a l r, Run w p a l ∧ Run w (f a) b r ∧ xs = l ++ r := by
  unfold Run at *
  rw [next,OracleProgram.run_bind,ObservationReplay.run_bind] at h
  cases eq : (OracleProgram.run p (shared w)).run with
  | mk o l =>
    rw [eq] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    cases o with
    | none =>
      change (none : Option B) = some b at h1
      contradiction
    | some a =>
      exact ⟨a,l,(OracleProgram.run (f a) (shared w)).run.2,rfl,Prod.ext h1 rfl,h2.symm⟩

theorem done {x y : A} (h : Run w (.pure (some x)) y xs) : x = y ∧ xs = [] := by
  change (some x,[]) = (some y,xs) at h
  simp only [Prod.mk.injEq,Option.some.injEq] at h
  exact ⟨h.1,h.2.symm⟩

variable {n : ℕ} (pr : Digest) (fuel : ℕ) (tag : Input)

abbrev Frames (n : ℕ) := Vec n → Fin n → Step

def Causal (f : Frames n) :=
  ∀ x y i, (∀ j < i, x j = y j) → f x i = f y i

def rest (f : Frames (n+1)) (x : K) : Frames n := fun v => Fin.tail (f (Fin.cons x v))

theorem tail {f : Frames (n+1)} (h : Causal f) (x : K) : Causal (rest f x) := by
  intro u v i eq
  apply h _ _ i.succ
  intro j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp
  · intro lt
    rw [Fin.cons_succ,Fin.cons_succ,eq l (Fin.succ_lt_succ_iff.mp lt)]

def draw : (n : ℕ) → Frames n → Input → Check (Series n)
  | 0, _, pre => .pure (some ⟨pre,Fin.elim0⟩)
  | n+1, f, pre =>
    next (scalar pr fuel tag (pre ++ (f 0 0).extra)) fun x =>
    next (draw n (rest f x.2) x.1) fun t =>
      .pure (some ⟨t.post,Fin.cons x.2 t.xs⟩)

theorem shifted (s : Fin (n+1) → Step) (x : K) (v : Vec n) (c : K) (j : Fin n) :
    prior s (Fin.cons x v) c j.succ = prior (Fin.tail s) v ((s 0).update x) j := by
  simp only [prior,Fin.val_succ,Nat.succ_ne_zero,↓reduceDIte,Nat.add_sub_cancel]
  split
  · rename_i hj
    have e : (⟨j.val,by omega⟩ : Fin (n+1)) = 0 := Fin.ext hj
    rw [e,Fin.cons_zero]
  · rename_i hj
    let l : Fin n := ⟨j.val-1,by omega⟩
    have e : (⟨j.val,by omega⟩ : Fin (n+1)) = l.succ := Fin.ext (by simp [l]; omega)
    rw [e,Fin.cons_succ]
    rfl

theorem replay {f : Frames n} {pre : Input} {t : Series n} {c : K}
    (early : Causal f) (h : Run w (draw pr fuel tag n f pre) t xs)
    (valid : ∀ i, (f t.xs i).valid (prior (f t.xs) t.xs c i)) :
    Run w (loop pr fuel tag n (f t.xs) pre c) t xs := by
  induction n generalizing c pre xs with
  | zero => exact h
  | succ n ih =>
    rw [draw] at h
    obtain ⟨x,l,r,first,more,rfl⟩ := parts h
    obtain ⟨u,v,z,second,last,rfl⟩ := parts more
    obtain ⟨rfl,rfl⟩ := done last
    let s := f (Fin.cons x.2 u.xs)
    have head : (s 0).valid c := valid 0
    have stable : s 0 = f 0 0 := early _ _ _ (by intro i lt; exact False.elim (Fin.not_lt_zero i lt))
    have later (i : Fin n) : ((Fin.tail s) i).valid
        (prior (Fin.tail s) u.xs ((s 0).update x.2) i) := by
      rw [← shifted s x.2 u.xs c]
      exact valid i.succ
    have sub := ih (tail early x.2) second later
    rw [loop,WhirForkExecution.guard,ite_eq_left head]
    refine join (a := x) (xs := l) ?_ (join sub (pure_run _ _))
    change Run w (scalar pr fuel tag (pre ++ (s 0).extra)) x l
    rw [stable]
    exact first

end
end FormalProof4FHE.HasteBoots.WhirHonestLoop
