module
public import FormalProof4FHE.HasteBoots.HayateSwitchDialogue

@[expose] public section
/-! Transcript prefixes are the addresses of oracle requests. The prefix records
every previous message and challenge, including the message immediately
before a challenge. The root of each draw has depth zero in its subtree. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

namespace Dialogue

variable {Y : Type} [Fintype Y] {D R n : ℕ}


def Addr : Dialogue Y D R → Type
  | .finish _ => Empty
  | @Dialogue.send _ _ _ _ _ _ _ k => Σ t, (k t).Addr
  | @Dialogue.draw _ _ _ _ _ _ _ _ k => Option (Σ x, (k x).Addr)

instance addresses (p : Dialogue Y D R) : Fintype p.Addr := by
  induction p with
  | finish => exact inferInstanceAs (Fintype Empty)
  | @send T _ _ k ih =>
    letI : ∀ t, Fintype (k t).Addr := ih
    exact inferInstanceAs (Fintype (Σ t, (k t).Addr))
  | @draw X _ _ r k ih =>
    letI : ∀ x, Fintype (k x).Addr := ih
    exact inferInstanceAs (Fintype (Option (Σ x, (k x).Addr)))

def depth : (p : Dialogue Y D R) → p.Addr → ℕ
  | .finish _,a => nomatch a
  | @Dialogue.send _ _ _ _ _ _ _ k,a => (k a.1).depth a.2
  | @Dialogue.draw _ _ _ _ _ _ _ _ k,a => a.elim 0 fun t => (k t.1).depth t.2 + 1

/-- Local test at any prefix, even an unreachable one. Only a transition
out of a protected node, including exhaustion there, can be charged. -/
def bad : (p : Dialogue Y D R) → ℕ → p.Addr → Y → Prop
  | .finish _,_,a,_ => nomatch a
  | @Dialogue.send _ _ _ _ _ _ _ k,n,a,y => (k a.1).bad n a.2 y
  | @Dialogue.draw _ _ _ _ _ _ _ r k,n,a,y =>
    a.elim (Protected n (.draw r k) ∧
      (r.read y).elim True fun x => ¬Protected (n - r.cost) (k x))
      fun t => (k t.1).bad (n - r.cost) t.2 y

theorem small (p : Dialogue Y D R) (n : ℕ) (a : p.Addr) :
    (univ.filter (p.bad n a)).card * R ≤ Fintype.card Y := by
  induction p generalizing n with
  | finish => exact nomatch a
  | send k ih => exact ih a.1 n a.2
  | @draw X _ _ r k ih =>
    change Option (Σ x, (k x).Addr) at a
    cases a with
    | none =>
      by_cases h : Protected n (.draw r k)
      · simpa only [bad,Option.elim_none,h,true_and] using (after_draw h).2
      · simp [bad,h]
    | some t => exact ih t.1 _ t.2

/-- Execution counts a truncated field response as a win. -/
def win : (p : Dialogue Y D R) → p.Play → (p.Addr → Y) → Prop
  | .finish b,_,_ => b
  | @Dialogue.send _ _ _ _ _ _ _ k,a,f => (k a.1).win a.2 fun t => f ⟨a.1,t⟩
  | @Dialogue.draw _ _ _ _ _ _ _ r k,a,f => (r.read (f none)).elim True fun x =>
    (k x).win (a x) fun t => f (some ⟨x,t⟩)

/-- Replay stops immediately before reading response number i. -/
def locate : (p : Dialogue Y D R) → p.Play → (p.Addr → Y) → ℕ → Option p.Addr
  | .finish _,_,_,_ => none
  | @Dialogue.send _ _ _ _ _ _ _ k,a,f,i => ((k a.1).locate a.2 (fun t => f ⟨a.1,t⟩) i).map (fun t => ⟨a.1,t⟩)
  | @Dialogue.draw _ _ _ _ _ _ _ r k,a,f,i => match i with
    | 0 => some none
    | i+1 => (r.read (f none)).bind fun x =>
        ((k x).locate (a x) (fun t => f (some ⟨x,t⟩)) i).map fun t => some ⟨x,t⟩

theorem causal (p : Dialogue Y D R) (a : p.Play) (i : ℕ)
    (f g : p.Addr → Y) (same : ∀ t, p.depth t < i → f t = g t) :
    p.locate a f i = p.locate a g i := by
  induction p generalizing i with
  | finish => rfl
  | send k ih =>
    rw [locate,locate]
    exact congrArg (Option.map _) (ih a.1 a.2 i _ _ fun t => same ⟨a.1,t⟩)
  | draw r k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [locate,locate,same none (Nat.zero_lt_succ i)]
      cases r.read (g none) with
      | none => rfl
      | some x =>
        exact congrArg (Option.map (fun t => some (⟨x,t⟩ : Σ z, (k z).Addr))) (ih x (a x) i
          (fun t => f (some ⟨x,t⟩)) (fun t => g (some ⟨x,t⟩))
          fun t ht => same (some ⟨x,t⟩) (Nat.succ_lt_succ ht))

theorem cover (p : Dialogue Y D R) (h : Protected n p) (a : p.Play) (f : p.Addr → Y)
    (hw : p.win a f) : ∃ i < n, ∃ t, p.locate a f i = some t ∧
      p.depth t = i ∧ p.bad n t (f t) := by
  induction p generalizing n with
  | finish => exact (reject h hw).elim
  | send k ih =>
    obtain ⟨i,hi,t,loc,dep,hit⟩ := ih a.1 (after_send h a.1) a.2
      (fun t => f ⟨a.1,t⟩) hw
    exact ⟨i,hi,⟨a.1,t⟩,by rw [locate,loc]; rfl,dep,hit⟩
  | draw r k ih =>
    have pos := r.positive
    have size := (after_draw h).1
    have root : 0 < n := pos.trans_le size
    rw [win] at hw
    cases eq : r.read (f none) with
    | none =>
      exact ⟨0,root,none,rfl,rfl,h,by rw [eq]; trivial⟩
    | some x =>
      by_cases ok : Protected (n-r.cost) (k x)
      · rw [eq] at hw
        obtain ⟨i,hi,t,loc,dep,hit⟩ := ih x ok (a x) (fun t => f (some ⟨x,t⟩)) hw
        refine ⟨i+1,by omega,some ⟨x,t⟩,?_,congrArg Nat.succ dep,hit⟩
        simp only [locate,eq,Option.bind_some,loc]
        rfl
      · exact ⟨0,root,none,rfl,rfl,h,by rw [eq]; exact ok⟩

/-- Pathwise causality also permits a partial decoding of compressed
addresses. Only earlier requests on this particular run need to decode. -/
theorem replay (p : Dialogue Y D R) (a : p.Play) (i : ℕ)
    (f g : p.Addr → Y)
    (same : ∀ j < i, ∀ t, p.locate a f j = some t → f t = g t) :
    p.locate a f i = p.locate a g i := by
  induction p generalizing i with
  | finish => rfl
  | send k ih =>
    rw [locate,locate]
    refine congrArg (Option.map _) (ih a.1 a.2 i _ _ ?_)
    intro j hj t e
    apply same j hj ⟨a.1,t⟩
    rw [locate,e]
    rfl
  | draw r k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [locate,locate,← same 0 (Nat.zero_lt_succ _) none rfl]
      cases eq : r.read (f none) with
      | none => rfl
      | some x =>
        refine congrArg (Option.map (fun t => some (⟨x,t⟩ : Σ z, (k z).Addr)))
          (ih x (a x) i (fun t => f (some ⟨x,t⟩)) (fun t => g (some ⟨x,t⟩)) ?_)
        intro j hj t e
        apply same (j+1) (Nat.succ_lt_succ hj) (some ⟨x,t⟩)
        simp only [locate,eq,Option.bind_some,e]
        rfl

end Dialogue

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
