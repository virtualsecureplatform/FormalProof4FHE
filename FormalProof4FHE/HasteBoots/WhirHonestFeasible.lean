module
public import FormalProof4FHE.HasteBoots.WhirHonestTreeRisk

@[expose] public section
/-! Prune impossible continuations using the shared oracle and a set of feasible worlds. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFeasible
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirGroundQueries (answer)
open WhirHonestLocalScope (allowed)
open WhirHonestBranchReplay (reads branches)
open WhirHonestBranchCode (width factor)
open scoped Classical
noncomputable section

variable {X D : Type} (s : Set World)

def sample : World := if h : s.Nonempty then h.choose else fun _ => 0

theorem member (h : s.Nonempty) : sample s ∈ s := by
  rw [sample,dite_eq_left h]
  exact h.choose_spec

/-- Keep all worlds which select the same residual program, even if their bytes differ. -/
def fiber (label : World → Program X) (p : Program X) :=
  {w | w ∈ s ∧ label w = p}

def route (r : World → D) (k : D → Program X) (d : D) :=
  if (fiber s (k ∘ r) (k d)).Nonempty then d else r (sample s)

def child (r : World → D) (k : D → Program X)
    (sub : D → Set World → Program X) (d : D) :=
  let y := route s r k d
  sub y (fiber s (k ∘ r) (k y))

def reduce (p : Program X) (fallback : Program X) :=
  if ∀ w ∈ s, answer p w = answer p (sample s) then .pure (answer p (sample s)) else fallback

def ask (ctor : (D → Program X) → Program X) (k : D → Program X) (d : D) :=
  if ∀ y, k y = k d then k d else ctor k

def trim : Program X → Set World → Program X
  | .pure a,_ => .pure a
  | .start _ tail,s => trim tail s
  | .read x off n k,s =>
    let r := fun w => bytes (shared w) x off n
    reduce s (.read x off n k)
      (ask (.read x off n) (child s r k (fun y => trim (k y))) (r (sample s)))
  | .hash x k,s =>
    let r := fun w => sha512 (shared w) x
    reduce s (.hash x k)
      (ask (.hash x) (child s r k (fun y => trim (k y))) (r (sample s)))

def residual (r : World → D) (k : D → Program X) (p : Program X) :=
  let q := if (fiber s (k ∘ r) p).Nonempty then p else k (r (sample s))
  trim q (fiber s (k ∘ r) q)

theorem via (r : World → D) (k : D → Program X) (d : D) :
    child s r k (fun y => trim (k y)) d = residual s r k (k d) := by
  unfold child residual route
  split <;> rfl

theorem actual (r : World → D) (k : D → Program X) (w : World) (hw : w ∈ s) :
    child s r k (fun y => trim (k y)) (r w) =
      trim (k (r w)) (fiber s (k ∘ r) (k (r w))) := by
  have hit : (fiber s (k ∘ r) (k (r w))).Nonempty := ⟨w,hw,rfl⟩
  rw [via,residual,ite_eq_left hit]

theorem smaller {n : ℕ} (r : World → D) (k : D → Program X) (d : (Fin n → Byte) → D) :
    width (fun y => child s r k (fun a => trim (k a)) (d y)) ≤ width (fun y => k (d y)) := by
  exact factor _ (Set.rangeFactorization (fun y => k (d y)))
    (fun p => residual s r k p.val) (fun y => via s r k (d y))

theorem forced (r : World → D) (k : D → Program X) (h : s.Nonempty)
    (same : ∀ w ∈ s, k (r w) = k (r (sample s))) (d : D) :
    child s r k (fun a => trim (k a)) d =
    child s r k (fun a => trim (k a)) (r (sample s)) := by
  rw [via,via]
  by_cases hit : (fiber s (k ∘ r) (k d)).Nonempty
  · obtain ⟨w,hw,eq⟩ := hit
    rw [← eq,Function.comp_apply,same w hw]
  · have ok : (fiber s (k ∘ r) (k (r (sample s)))).Nonempty := ⟨_,member s h,rfl⟩
    unfold residual
    rw [ite_eq_right hit,ite_eq_left ok]

def Better (w : World) (a b : Program X) :=
  answer a w = answer b w ∧ reads w a ≤ reads w b ∧ branches w a ≤ branches w b

theorem positive (w : World) (p : Program X) : 1 ≤ branches w p := by
  obtain ⟨j,lt,_⟩ := WhirHonestBranchReplay.exactReplay p w
  exact Nat.zero_lt_of_lt lt

theorem reduced (w : World) (hw : w ∈ s) (p fallback : Program X)
    (ok : Better w fallback p) : Better w (reduce s p fallback) p := by
  unfold reduce
  split
  · rename_i h
    exact ⟨(h w hw).symm,Nat.zero_le _,positive w p⟩
  · exact ok

private theorem query {n : ℕ} (w : World) (hw : w ∈ s)
    (x : Input) (r : World → D) (d : (Fin n → Byte) → D)
    (ctor : (D → Program X) → Program X)
    (spec : ∀ g, answer (ctor g) w = answer (g (r w)) w ∧
      reads w (ctor g) = (if allowed x then 1 else 0) + reads w (g (r w)) ∧
      branches w (ctor g) = (if allowed x then 1 else width (fun y => g (d y))) *
        branches w (g (r w)))
    (k : D → Program X)
    (ih : ∀ y t, w ∈ t → Better w (trim (k y) t) (k y)) :
    Better w (reduce s (ctor k)
      (ask ctor (child s r k (fun y => trim (k y))) (r (sample s)))) (ctor k) := by
  let f := child s r k (fun y => trim (k y))
  have ok : Better w (f (r w)) (k (r w)) := by
    unfold f
    rw [actual s r k w hw]
    exact ih _ _ ⟨hw,rfl⟩
  obtain ⟨eq,le,lt⟩ := ok
  apply reduced s w hw
  change Better w (ask ctor f _) _
  unfold ask
  split
  · rename_i fixed
    rw [← fixed (r w)]
    unfold Better
    rw [(spec k).1,(spec k).2.1,(spec k).2.2]
    refine ⟨eq,le.trans (Nat.le_add_left _ _),lt.trans (Nat.le_mul_of_pos_left _ ?_)⟩
    split
    · exact Nat.zero_lt_one
    · obtain ⟨j,hj,_⟩ := WhirHonestBranchCode.encode
        (fun y => k (d y)) (fun _ => 0) 0 1 Nat.zero_lt_one
      rw [mul_one] at hj
      exact Nat.zero_lt_of_lt hj
  · unfold Better
    rw [(spec k).1,(spec k).2.1,(spec k).2.2,(spec f).1,(spec f).2.1,(spec f).2.2]
    refine ⟨eq,Nat.add_le_add_left le _,Nat.mul_le_mul ?_ lt⟩
    split
    · exact le_rfl
    · exact smaller s r k d

theorem replay (p : Program X) (w : World) (hw : w ∈ s) : Better w (trim p s) p := by
  induction p generalizing s with
  | pure a => exact ⟨rfl,le_rfl,le_rfl⟩
  | start x tail ih =>
    obtain ⟨eq,le,lt⟩ := ih s hw
    refine ⟨?_,le,lt⟩
    unfold answer
    rw [trim,run,ObservationReplay.run_bind]
    exact eq
  | read x off n k ih =>
    rw [trim]
    apply query s w hw x (fun u => bytes (shared u) x off n)
      (n := n) List.ofFn (.read x off n) _ k ih
    intro g
    refine ⟨?_,rfl,rfl⟩
    unfold answer
    rw [run,ObservationReplay.run_bind]
    rfl
  | hash x k ih =>
    rw [trim]
    apply query s w hw x (fun u => sha512 (shared u) x)
      (n := 64) id (.hash x) _ k ih
    intro g
    refine ⟨?_,rfl,rfl⟩
    unfold answer
    rw [run,ObservationReplay.run_bind]
    rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestFeasible
