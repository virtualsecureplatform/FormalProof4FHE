module
public import FormalProof4FHE.HasteBoots.HayateRustInvocation
public import FormalProof4FHE.HasteBoots.HayateRustAccepted

@[expose] public section
/-!
# Prepared PQ128 verification

Recover the setup field, original arguments, and the total number of
gates from each of the four compiled Prepared methods. The gate test
is an external computation interpreted by its Aeneas implementation.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustPrepared

open HayateRustCalls HayateRustRun HayateRustSource HayateRustControl
open HayateRustInvocation HayateRustAccepted
open HayateRustFlow (Follows)

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

variable {α S : Type} {model : Model α} {fx : Effects α S}
    {a : Call α} {x y : S} {es : List (Line α S)}
def prepared : Surface → Nat
  | .direct16 => serveDirect.id
  | .batch16 => serveBatch.id
  | .nand17 => servePrefix.id
  | .wired17 => serveWired.id

def demo : Surface → Nat
  | .direct16 => callReadyDirect.id
  | .batch16 => callReadyBatch.id
  | .nand17 => callReadyPrefix.id
  | .wired17 => callReadyWired.id

def count (s : Surface) (stmt : Value α) : Nat :=
  match s with
  | .direct16 => 1
  | .wired17 => (stmt.get 1).len
  | _ => stmt.len

abbrev method := "snarks::packed_pbs::canonical::classical::public_key::pq128_gate_count"
abbrev Test := Nat → Bool → Bool → Prop

def checked (fx : Effects α S) (test : Test) : Effects α S where
  region := fx.region
  leaf n c x y := fx.leaf n c x y ∧ (n = method → x = y ∧
    ∃ size batch accepted, c.arg 0 = .word size ∧ c.arg 1 = .flag batch ∧
      c.out = .flag accepted ∧ test size batch accepted)

variable {test : Test}

theorem forgetTest {fn : Target} (h : Accepts model (checked fx test) fn a x y) :
    Accepts model fx fn a x y :=
  refineCalls (fx := checked fx test) (fun _ _ _ _ p => p.1) (fun _ _ _ _ _ p _ => p) h

theorem single (order : Follows [⟨[],[1]⟩] es) (ac : Across x es y) :
    ∃ c, es = [⟨1,true,⟨c,x,y⟩⟩] := by
  cases order with
  | repeatCall _ impossible => cases impossible
  | advance _ here tail =>
    simp at here
    subst_vars
    cases tail
    cases ac with
    | cons _ _ c rest => cases rest; exact ⟨c,rfl⟩

theorem twice (order : Follows [⟨[],[1]⟩,⟨[],[2]⟩] es) (ac : Across x es y) :
    ∃ d t c, es = [⟨1,true,⟨d,x,t⟩⟩,⟨2,true,⟨c,t,y⟩⟩] := by
  cases order with
  | repeatCall _ impossible => cases impossible
  | advance _ here tail =>
    simp at here
    subst_vars
    cases tail with
    | repeatCall _ impossible => cases impossible
    | advance _ next done =>
      simp at next
      subst_vars
      cases done
      cases ac with
      | cons _ _ d rest =>
        cases rest with
        | cons _ _ c last => cases last;exact ⟨d,_,c,rfl⟩
theorem delegated (s : Surface)
    (h : Accepts model fx (.body (demo s)) a x y) :
    ∃ c, c.arg 0 = a.arg 0 ∧ c.arg 1 = a.arg 1 ∧ c.arg 2 = a.arg 2 ∧
      Accepts model fx (.body (prepared s)) c x y := by
  obtain ⟨_,es,_,order,ac,bound⟩ := frame h
  cases s <;> (
    obtain ⟨c,rfl⟩ := single order ac
    obtain ⟨⟨_,_,args⟩,go⟩ := bound _ List.mem_cons_self
    exact ⟨c,args.1,args.2.1,args.2.2.1,go⟩)
def Allowed (test : Test) (s : Surface) (stmt : Value α) :=
  s ≠ .direct16 → test (count s stmt) (decide (s = .batch16)) true

theorem tested {d : Call α} {n : Nat} {b : Bool} {t : S}
    (run : Accepts model (checked fx test) (.foreign method) d x t)
    (size : d.arg 0 = .word n) (batch : d.arg 1 = .flag b)
    (result : ([1] : List Nat).contains d.out.tag = true) :
    x = t ∧ test n b true := by
  obtain ⟨same,N,B,R,hn,hb,hr,pass⟩ := (external run).2 rfl
  have en := Value.word.inj (size.symm.trans hn)
  have eb := Value.flag.inj (batch.symm.trans hb)
  rw [hr] at result
  cases R
  · cases result
  · exact ⟨same,en.symm ▸ eb.symm ▸ pass⟩

def Forward (model : Model α) (fx : Effects α S) (s : Surface)
    (a : Call α) (x y : S) :=
  ∃ c, c.arg 0 = (a.arg 0).get 0 ∧ c.arg 1 = ((a.arg 0).get 1).get 0 ∧
    c.arg 2 = a.arg 1 ∧ c.arg 3 = a.arg 2 ∧ Accepts model fx (.body s.id) c x y

theorem gate (s : Surface) (h : Accepts model (checked fx test) (.body (prepared s)) a x y) :
    Allowed test s (a.arg 1) ∧ Forward model fx s a x y := by
  obtain ⟨r,es,path,order,ac,bound⟩ := frame h
  cases s with
  | direct16 =>
    obtain ⟨c,rfl⟩ := single order ac
    obtain ⟨⟨_,_,args⟩,go⟩ := bound _ List.mem_cons_self
    exact ⟨fun ne => (ne rfl).elim,c,args.1,args.2.1,args.2.2.1,args.2.2.2.1,forgetTest go⟩
  | batch16 | nand17 | wired17 =>
    obtain ⟨d,t,c,rfl⟩ := twice order ac
    obtain ⟨⟨out,_,inputs⟩,check⟩ := bound _ List.mem_cons_self
    obtain ⟨⟨_,_,args⟩,go⟩ := bound _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have pass : ([1] : List Nat).contains (r 1).tag = true := by
      let f : Guard → Bool := fun g => g.admits (eval model a r g.expr).tag
      first
        | have claim := serveBatch.tests (f := f) path 0 (by decide) ⟨5,6,.ret 1,true,[1]⟩ rfl
          exact beq_iff_eq.mp claim
        | have claim := servePrefix.tests (f := f) path 0 (by decide) ⟨5,6,.ret 1,true,[1]⟩ rfl
          exact beq_iff_eq.mp claim
        | have claim := serveWired.tests (f := f) path 0 (by decide) ⟨5,6,.ret 1,true,[1]⟩ rfl
          exact beq_iff_eq.mp claim
    change r 1 = d.out at out
    rw [out] at pass
    obtain ⟨same,ok⟩ := tested check inputs.1 inputs.2.1 pass
    change x = t at same
    subst t
    exact ⟨fun _ => ok,c,args.1,args.2.1,args.2.2.1,args.2.2.2.1,forgetTest go⟩
def entry (s : Surface) (exampleCall : Bool) :=
  if exampleCall then demo s else prepared s

theorem forwarded (s : Surface) (exampleCall : Bool)
    (h : Accepts model (checked fx test) (.body (entry s exampleCall)) a x y) :
    Allowed test s (a.arg 1) ∧ Forward model fx s a x y := by
  cases exampleCall
  · exact gate s h
  · obtain ⟨c,eq₀,eq₁,eq₂,run⟩ := delegated s h
    have h := gate s run
    unfold Forward at h
    rw [eq₀,eq₁,eq₂] at h
    exact h
end
end FormalProof4FHE.HasteBoots.HayateRustPrepared
