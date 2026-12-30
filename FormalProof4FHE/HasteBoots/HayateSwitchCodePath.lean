module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeLive

@[expose] public section
/-! Bounded paths and total returns for release helpers. A path
specifies only the locals read by its continuation, so its cost and
postcondition compose across branches with different live sets. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type}

namespace Code


structure Entry (X H : Type) where
  pc : Nat
  live : Live X
  state : H

def Entry.start (e : Entry X H) (b : Bank X) : Progress X H :=
  .atBlock e.pc ⟨writeAll b e.live,e.state⟩

def Entry.before (e : Entry X H) (vm : Machine X H) (p : Body) (b : Bank X) (n : Nat) :=
  match vm.run p (e.start b) n with
  | .atBlock i m =>
    match p.blocks.find? (fun (block : BasicBlock) => block.number == i) with
    | some block => {m with slots := Bank.update vm.globals m.slots block.body}
    | none => m
  | _ => args [] e.state

def Entry.has (e : Entry X H) (o : Progress X H) :=
  ready e.pc e.live e.state o

theorem Entry.restart {e : Entry X H} {o : Progress X H} (ok : e.has o) :
    ∃ b, o = e.start b := by
  cases o with
  | atBlock i m =>
    obtain ⟨rfl,h,hx⟩ := ok
    refine ⟨m.slots,?_⟩
    rw [Entry.start,unchanged hx,← h]
  | _ => cases ok

def Path (vm : Machine X H) (p : Body) (e : Entry X H) (n : Nat) (f : Entry X H) :=
  ∀ b, f.has (vm.run p (e.start b) n)

def Total (vm : Machine X H) (p : Body) (e : Entry X H) (n : Nat) (post : Cell X → H → Prop) :=
  ∀ b, ∃ v h, vm.run p (e.start b) n = .returned v h ∧ post v h

variable {vm : Machine X H} {p : Body} {e f g : Entry X H} {n k m : Nat}
    {post : Cell X → H → Prop}

theorem Path.trans (h : Path vm p e n f) (t : Path vm p f k g) :
    Path vm p e (n+k) g := by
  intro b
  obtain ⟨c,w⟩ := Entry.restart (h b)
  rw [Machine.run_add,w]
  exact t c

theorem Total.use (h : Total vm p e n post) {o : Progress X H} (eq : e.has o) :
    ∃ v s, vm.run p o n = .returned v s ∧ post v s := by
  obtain ⟨b,rfl⟩ := Entry.restart eq
  exact h b

theorem Total.weaken (h : Total vm p e n post) (bound : n ≤ m) : Total vm p e m post := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le bound
  intro b
  obtain ⟨v,s,done,ok⟩ := h b
  exact ⟨v,s,by rw [Machine.run_add,done,Machine.returned],ok⟩

theorem Total.after (t : Total vm p f k post) (h : Path vm p e n f) (bound : n + k ≤ m) :
    Total vm p e m post := by
  apply Total.weaken _ bound
  intro b
  rw [Machine.run_add]
  exact t.use (h b)

theorem Total.returned {v : Cell X} {s : H}
    (h : ∀ b, vm.run p (e.start b) n = .returned v s)
    (ok : post v s) : Total vm p e n post :=
  fun b => ⟨v,s,h b,ok⟩

end Code

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
