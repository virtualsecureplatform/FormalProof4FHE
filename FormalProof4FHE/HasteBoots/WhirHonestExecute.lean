module
public import FormalProof4FHE.HasteBoots.WhirFinalCode

@[expose] public section
/-! Generate the honest quadratic messages online. Only scalar fuel
exhaustion can stop generation. Replay checks the exact returned trace. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestExecute
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedSumcheck (State alphaTag honest endpoints eval_fold folds)
open WhirPublicRounds (Poly values frame)
open WhirProofLoop (execute advance Record challenges)
open WhirForkExecution (scalar)
open WhirGroundQueries (answer)
open WhirGateFailure (Exhausted exhausted)
open WhirHonestPrepare (success ensure_iff)
noncomputable section

def poly (s : State K) : Poly :=
  fun i => WhirClaimWords.encode (honest (s.size/2) s.row s.weight i) (fun _ => false)

theorem decoded (s : State K) : values (poly s) = honest (s.size/2) s.row s.weight :=
  funext fun _ => WhirClaimWords.decoded _ _

theorem correct (s : State K) (x : K) : (s.next (values (poly s)) x).Correct := by
  rw [decoded]
  exact (eval_fold _ _ _ _).symm

variable (w : World) (pr : Digest) (round fuel : ℕ)

def input (s : State K) (j : ℕ) (pre : Input) := pre ++ frame round j (poly s)

abbrev Result (h : ℕ) := (Fin h → Poly) × Record h

def generate : (h : ℕ) → State K → ℕ → Input → Option (Result h)
  | 0, _, _, _ => some (Fin.elim0,Fin.elim0)
  | h+1, s, j, pre =>
    (answer (scalar pr fuel alphaTag (input round s j pre)) w).bind fun x =>
    (generate h (s.next (values (poly s)) x.2) (j+1) x.1).bind fun y =>
    some (Fin.cons (poly s) y.1,Fin.cons x y.2)

def Stalled : ℕ → State K → ℕ → Input → Prop
  | 0, _, _, _ => False
  | h+1, s, j, pre =>
    Exhausted pr fuel w alphaTag (input round s j pre) ∨
    ∃ x, answer (scalar pr fuel alphaTag (input round s j pre)) w = some x ∧
      Stalled h (s.next (values (poly s)) x.2) (j+1) x.1

theorem failure (h : ℕ) (s : State K) (j : ℕ) (pre : Input) :
    generate w pr round fuel h s j pre = none ↔ Stalled w pr round fuel h s j pre := by
  induction h generalizing s j pre with
  | zero => simp [generate,Stalled]
  | succ h ih =>
    rw [generate,Stalled,← exhausted]
    cases eq : answer (scalar pr fuel alphaTag (input round s j pre)) w with
    | none => simp
    | some x =>
      rw [Option.bind_some]
      cases rest : generate w pr round fuel h (s.next (values (poly s)) x.2) (j+1) x.1 <;>
        simp [← ih,rest]

theorem replay (h : ℕ) (s : State K) (j : ℕ) (pre : Input) (out : Result h)
    (ok : s.Correct) (n : ℕ) (size : s.size = 2^h*n)
    (gen : generate w pr round fuel h s j pre = some out) :
    answer (execute pr round fuel h out.1 j pre s.sigma) w = some out.2 ∧
    (advance h out.1 out.2 s).Correct ∧ (advance h out.1 out.2 s).size = n := by
  induction h generalizing s j pre with
  | zero =>
    rw [generate,Option.some.injEq] at gen
    subst out
    exact ⟨rfl,ok,by simpa [advance] using size⟩
  | succ h ih =>
    rw [generate] at gen
    cases eq : answer (scalar pr fuel alphaTag (input round s j pre)) w with
    | none => simp [eq] at gen
    | some x =>
      let t := s.next (values (poly s)) x.2
      rw [eq,Option.bind_some] at gen
      cases rest : generate w pr round fuel h t (j+1) x.1 with
      | none => rw [rest] at gen; contradiction
      | some y =>
        rw [rest,Option.bind_some,Option.some.injEq] at gen
        subst out
        rw [pow_succ',mul_assoc] at size
        have sz : t.size = 2^h*n := by change s.size/2 = _; omega
        obtain ⟨run,corr,len⟩ := ih t (j+1) x.1 y (correct s x.2) sz rest
        simp only [advance,execute,Fin.cons_zero,Fin.tail_cons,ensure_iff,success]
        refine ⟨⟨?_,x,eq,y.2,run,rfl⟩,corr,len⟩
        rw [decoded,endpoints,show 2*(s.size/2) = s.size by omega]
        exact ok

theorem rows (h : ℕ) (msg : Fin h → Poly) (out : Record h) (s : State K) :
    (advance h msg out s).row = folds (List.ofFn (challenges out)) s.row ∧
    (advance h msg out s).weight = folds (List.ofFn (challenges out)) s.weight := by
  induction h generalizing s with
  | zero => simp [advance,folds]
  | succ h ih =>
    rw [advance,List.ofFn_succ,folds,folds]
    exact ih _ _ _

theorem exists_replay (h : ℕ) (s : State K) (j : ℕ) (pre : Input)
    (ok : s.Correct) (n : ℕ) (size : s.size = 2^h*n)
    (fuelOk : ¬ Stalled w pr round fuel h s j pre) :
    ∃ out : Result h, generate w pr round fuel h s j pre = some out ∧
      answer (execute pr round fuel h out.1 j pre s.sigma) w = some out.2 ∧
      (advance h out.1 out.2 s).Correct ∧ (advance h out.1 out.2 s).size = n := by
  obtain ⟨out,gen⟩ := Option.ne_none_iff_exists'.mp (mt (failure ..).mp fuelOk)
  exact ⟨out,gen,replay w pr round fuel h s j pre out ok n size gen⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestExecute
