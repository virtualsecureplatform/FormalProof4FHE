module
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
/-!
# Necessary return tags independent of data and guard observations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustReturnPlace

open HayateRustMir
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


/-- A necessary condition on the return-place tag. A dead entry
    cannot occur on any finite normal return. -/
inductive Need
  | dead
  | zero
  | free
  deriving DecidableEq

def Need.holds (r : Register) : Need → Prop
  | .dead => False
  | .zero => r 0 = 0
  | .free => True

def Need.weaker : Need → Need → Bool
  | .free, _ | _, .dead | .zero, .zero => true
  | _, _ => false

abbrev Table := Nat → Need

def before (op : Instruction) (n : Need) : Need :=
  match n with
  | .zero => match op with
    | .put 0 (.tag v) => if v = 0 then .free else .dead
    | .put 0 _ | .invoke _ 0 .. => .free
    | _ => .zero
  | _ => n

def required (status : Table) (a : Arm) : Need :=
  if a.slot == 0 && a.positive && a.tags == [0] then .zero else status a.dst

def permitted (status : Table) (need : Need) (ops : List Instruction) : Destinations → Bool
  | .stop => true
  | .goto pc => need.weaker (ops.foldr before (status pc))
  | .choose arms => arms.all fun a => need.weaker (ops.foldr before (required status a))

def valid (m : Method) (status : Table) :=
  status 0 == .free && m.blocks.all fun b =>
    status (b.number+1) == .free ||
      permitted status (status (b.number+1)) b.instructions (b.endOp.exits m.checked)

variable {D : Type} {m : Method} {status : Table} {b : Block}
    {r u v : Register} {op : Instruction} {ops : List Instruction}
    {xs ts : List (Tick D)} {pc dst : Nat} {need n : Need} {ex : Destinations}

theorem Need.of_weaker (h : n.holds r) (ok : need.weaker n = true) :
    need.holds r := by
  cases need <;> cases n <;> simp_all [weaker,holds]

theorem prior (step : Step op r ts u) (post : n.holds u) :
    (before op n).holds r := by
  cases n with
  | dead => cases post
  | free => trivial
  | zero =>
    cases step with
    | put _ d k rhs allowed =>
      cases d with
      | succ _ => simpa [before,Need.holds,HayateRustMir.set] using post
      | zero =>
        cases rhs with
        | tag a =>
          obtain rfl : k = a := allowed
          simp only [Need.holds,HayateRustMir.set,ite_true] at post
          simp [before,post,Need.holds]
        | _ => trivial
    | invoke _ _ d _ _ _ _ =>
      cases d with
      | succ _ => simpa [before,Need.holds,HayateRustMir.set] using post
      | zero => trivial
    | _ => exact post

theorem earlier (steps : Steps ops r ts u) (post : n.holds u) :
    (ops.foldr before n).holds r := by
  induction steps with
  | nil => exact post
  | cons head _ ih => exact prior head (ih post)

theorem edge (steps : Steps ops r ts u) (term : Exit m b u ex xs dst)
    (checked : permitted status need ops ex = true)
    (post : (status dst).holds u) : need.holds r := by
  cases term with
  | goto => exact Need.of_weaker (earlier steps post) checked
  | @branch arms a _ mem takes =>
    apply Need.of_weaker _ (List.all_eq_true.mp checked _ mem)
    apply earlier steps
    unfold required
    split
    next h =>
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      simpa [Need.holds,Arm.allows,h.1.1,h.1.2,h.2] using takes
    · exact post

theorem permits (ok : valid m status = true) (path : Walk m pc r ts) :
    (status pc).holds r := by
  obtain ⟨base,checked⟩ := Bool.and_eq_true_iff.mp ok
  induction path with
  | done =>
    rw [beq_iff_eq.mp base]
    trivial
  | enter atBlock body term _ ih =>
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked _ atBlock) with free|rule
    · rw [beq_iff_eq.mp free]
      trivial
    · exact edge body term rule ih
end
end FormalProof4FHE.HasteBoots.HayateRustReturnPlace
