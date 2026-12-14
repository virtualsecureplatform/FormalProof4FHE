module
public import FormalProof4FHE.HasteBoots.WhirForkPath

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirForkExecution
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (shared)
open WhirGamma (completed)
open WhirGateLoop (Loop Batch Checks)
open WhirGateSteps (Msg boolean horner)
open WhirGateTransfer (rTag zTag)
open WhirGateReplay (rhoTag)
open OracleProgram (Program)
open scoped Classical
noncomputable section

abbrev Check (A : Type) := Program (Option A)
variable {A B : Type} {w : World} {log : List Observation}

def Passed (w : World) (log : List Observation) (p : Check A) (a : A) :=
  (OracleProgram.run p (shared w)).run.1 = some a ∧
  (OracleProgram.run p (shared w)).run.2.Sublist log

def next (p : Check A) (f : A → Check B) : Check B :=
  OracleProgram.bind p fun
    | some a => f a
    | none => .pure none

theorem split {p : Check A} {f : A → Check B} {b : B}
    (h : Passed w log (next p f) b) :
    ∃ a, Passed w log p a ∧ Passed w log (f a) b := by
  simp only [Passed,next,OracleProgram.run_bind,ObservationReplay.run_bind] at h
  cases eq : (OracleProgram.run p (shared w)).run.1 with
  | none =>
    rw [eq] at h
    have no : (none : Option B) = some b := h.1
    contradiction
  | some a =>
    rw [eq] at h
    exact ⟨a,⟨eq,(List.sublist_append_left _ _).trans h.2⟩,h.1,(List.sublist_append_right _ _).trans h.2⟩

theorem returned {a b : A} (h : Passed w log (.pure (some a)) b) : a = b :=
  Option.some.inj h.1

def guard (ok : Prop) (p : Check A) : Check A := if ok then p else .pure none

theorem checked {ok : Prop} {p : Check A} {a : A}
    (h : Passed w log (guard ok p) a) : ok ∧ Passed w log p a := by
  unfold guard at h
  split at h
  · exact ⟨by assumption,h⟩
  · have no : (none : Option A) = some a := h.1
    contradiction

variable (pr : Digest) (fuel : ℕ)
def scalar (tag pre : Input) : Check (Input × K) :=
  OracleProgram.bind
    (TypedFieldRequest.extension NativeFields.goldilocksModulus 4 7 fuel ⟨pre,pr⟩ .scalar tag 1) fun
      | .suspended _ => .pure none
      | .finished st tr => guard (tr.profile = pr) (.pure (some (tr.input,WhirRowReplay.scalarOf st)))

theorem sampled {tag pre : Input} {x : Input × K} (h : Passed w log (scalar pr fuel tag pre) x) :
    completed pr tag pre x.1 x.2 (shared w) log := by
  simp only [Passed,scalar,OracleProgram.run_bind,ObservationReplay.run_bind] at h
  let draw := WhirRowSearch.draw pr tag pre fuel (shared w)
  change (OracleProgram.run (match draw.1 with
    | .suspended _ => .pure none
    | .finished st tr => guard (tr.profile = pr) (.pure (some (tr.input,WhirRowReplay.scalarOf st))))
    (shared w)).run.1 = some x ∧ _ at h
  have sub : draw.2.Sublist log := (List.sublist_append_left _ _).trans h.2
  have ok := h.1
  cases eq : draw.1 with
  | suspended st =>
    rw [eq] at ok
    have no : (none : Option (Input × K)) = some x := ok
    contradiction
  | finished st tr =>
    rw [eq] at ok
    rcases tr with ⟨post,profile⟩
    by_cases he : profile = pr
    · subst profile
      simp only [guard,ite_true,OracleProgram.run,CanonicalTranscriptSampler.run_pure,Option.some.injEq] at ok
      subst x
      exact ⟨fuel,st,eq,rfl,sub.subset⟩
    · simp only [guard,he,ite_false,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at ok
      contradiction

structure Series (n : ℕ) where
  post : Input
  xs : Fin n → K

structure Step where
  extra : Input
  valid : K → Prop
  update : K → K

def loop (tag : Input) : (n : ℕ) → (Fin n → Step) → Input → K → Check (Series n)
  | 0, _, pre, _ => .pure (some ⟨pre,Fin.elim0⟩)
  | n+1, steps, pre, c =>
    guard ((steps 0).valid c) <|
    next (scalar pr fuel tag (pre ++ (steps 0).extra)) fun x =>
    next (loop tag n (Fin.tail steps) x.1 ((steps 0).update x.2)) fun t =>
      .pure (some ⟨t.post,Fin.cons x.2 t.xs⟩)

def prior {n : ℕ} (steps : Fin n → Step) (xs : Fin n → K) (c : K) (j : Fin n) :=
  if h : j.val = 0 then c else
    let i : Fin n := ⟨j.val - 1,by omega⟩
    (steps i).update (xs i)

theorem loop_ok {n : ℕ} {steps : Fin n → Step} {pre tag : Input} {c : K} {res : Series n}
    (h : Passed w log (loop pr fuel tag n steps pre c) res) :
    (∃ states : ℕ → Input, states 0 = pre ∧ states n = res.post ∧
      Loop pr w log tag states (fun i => (steps i).extra) res.xs) ∧
    ∀ i, (steps i).valid (prior steps res.xs c i) := by
  induction n generalizing pre c with
  | zero =>
    rw [loop] at h
    obtain rfl := returned h
    exact ⟨⟨fun _ => pre,rfl,rfl,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [loop] at h
    obtain ⟨valid,h⟩ := checked h
    obtain ⟨x,draw,h⟩ := split h
    obtain ⟨tail,looped,h⟩ := split h
    obtain rfl := returned h
    obtain ⟨⟨s,first,last,run⟩,ok⟩ := ih looped
    refine ⟨⟨(fun i => Nat.casesOn i pre s),rfl,last,?_⟩,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero,Fin.cons_zero,first]
        exact sampled pr fuel draw
      · simp only [Fin.val_succ,Fin.cons_succ]
        exact run j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact valid
      · have eq : prior steps (Fin.cons x.2 tail.xs) c j.succ =
            prior (Fin.tail steps) tail.xs ((steps 0).update x.2) j := by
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
        exact eq.symm ▸ ok j

open WhirMultiProof (Quartic)
open WhirGateWire (Four yFrame polyFrame endFrame values)

structure Gate (n : ℕ) where
  y : Quartic
  polys : Fin n → Four
  sent : Four

def cubic (j : ℕ) (p : Four) : Step :=
  ⟨polyFrame j p,fun claim => boolean (values p) = claim,horner (values p)⟩

variable {k : ℕ} [NeZero k] (b : Gate k)
def gate (pre : Input) : Check (Input × Batch k) :=
  next (loop pr fuel rTag k (fun _ => ⟨[],fun _ => True,id⟩) (pre ++ yFrame b.y) 0) fun r =>
  next (scalar pr fuel rhoTag r.post) fun rho =>
  guard (rho.2 ≠ 0) <|
  next (loop pr fuel zTag k (fun i => cubic i.val (b.polys i)) rho.1
    (boolean (values (b.polys 0)))) fun z =>
    .pure (some (z.post ++ endFrame b.sent,⟨b.y,b.polys,b.sent,r.xs,rho.2,z.xs⟩))

theorem gate_ok {pre : Input} {out : Input × Batch k}
    (h : Passed w log (gate pr fuel b pre) out) :
    Checks out.2 ∧ ∃ extra, out.1 = pre ++ extra ∧
      Nonempty (WhirGateLoop.Run out.2 pr w log pre (pre ++ extra)) := by
  obtain ⟨r,hr,h⟩ := split h
  obtain ⟨rho,scale,h⟩ := split h
  obtain ⟨nz,h⟩ := checked h
  obtain ⟨z,hz,h⟩ := split h
  obtain rfl := returned h
  obtain ⟨⟨rs,ini,mid,first⟩,_⟩ := loop_ok pr fuel hr
  obtain ⟨⟨zs,ini',last,second⟩,claims⟩ := loop_ok pr fuel hz
  let batch : Batch k := ⟨b.y,b.polys,b.sent,r.xs,rho.2,z.xs⟩
  let run : WhirGateLoop.Run batch pr w log pre (z.post ++ endFrame b.sent) :=
    ⟨rs,zs,ini,first,by rw [mid,ini']; exact sampled pr fuel scale,second,by rw [last]⟩
  have prefixOk : pre <+: z.post ++ endFrame b.sent := by
    have pref : pre <+: rs 0 := by rw [ini]; exact List.prefix_append _ _
    have firstEnd := WhirGateLoop.order first (Nat.zero_le k) le_rfl
    have secondEnd := WhirGateLoop.order second (Nat.zero_le k) le_rfl
    have into : zs k <+: z.post ++ endFrame b.sent := by rw [last]; exact List.prefix_append _ _
    exact pref.trans (firstEnd.trans ((WhirGateLoop.receipt run.scale).2.trans (secondEnd.trans into)))
  obtain ⟨extra,eq⟩ := prefixOk
  refine ⟨⟨nz,?_⟩,extra,eq.symm,⟨eq.symm ▸ run⟩⟩
  intro i
  change boolean (values (b.polys i)) = WhirGateLoop.claim batch i.val
  have hc := claims i
  change boolean (values (b.polys i)) = prior _ _ _ i at hc
  rw [hc,prior]
  split
  · rename_i h0
    rw [h0,WhirGateLoop.claim]
    rfl
  · rename_i hn
    let j : Fin k := ⟨i.val-1,by omega⟩
    have hi : i.val = j.val+1 := by simp [j]; omega
    conv => rhs; rw [hi,WhirGateLoop.claim]
    rw [show Fin.ofNat k j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
    rfl

end
end FormalProof4FHE.HasteBoots.WhirForkExecution
