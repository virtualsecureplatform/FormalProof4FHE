module
public import FormalProof4FHE.HasteBoots.HayateRustOperands

@[expose] public section
/-!
# Availability of Rust return values

A forward analysis records which call results must already have been
written, and which ones might have been written. Each normal edge checks
both inclusions. A backward discriminant invariant permits ignoring an
edge only if the callee cannot complete successfully through that edge.
The certificate also covers loops with several visits to the same call.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustDataFlow
open HayateRustMir HayateRustSimulation HayateRustCalls HayateRustFlow
open HayateRustRun HayateRustOperands

noncomputable section
variable {α S : Type} {a : Call α} {model : Model α} {m : Method}
    {j : Journal α} {mask possible : Nat}

/-- The only required path splits distinguish a disabled BEEP call
and the two lookup terminal continuations by the sixth zero-based
argument slot. For other methods we check all arms together. -/
inductive Mode
  | all
  | split (tag : Nat) (same : Bool)

def Mode.holds (a : Call α) : Mode → Prop
  | .all => True
  | .split tag same => ((a.arg 6).tag == tag) = same

def Mode.selects : Mode → Expr → Option Bool
  | .split 1 same, .arg 6 => some same
  | _, _ => none

def Mode.alwaysEnabled : Mode → Bool
  | .split 0 false => true
  | _ => false

def Mode.keep : Mode → Guard → Bool
  | .all, _ => true
  | .split t yes, g =>
    match g.expr, g.tags with
    | .arg 6, [v] => t != v || yes == g.positive
    | _, _ => true

variable {mode : Mode}

theorem Mode.keep_ok (fits : mode.holds a) {g : Guard}
    (h : evaluate model a j g = true) : mode.keep g = true := by
  cases mode with
  | all => rfl
  | split t yes =>
    rw [Mode.keep]
    split
    · next v expr tags =>
      by_cases eq : t = v
      · subst v
        change ((a.arg 6).tag == t) = yes at fits
        simp only [evaluate,value,Guard.admits,expr,eval,tags, List.contains_cons,
          List.contains_nil,Bool.or_false,beq_iff_eq] at h
        simp only [bne_self_eq_false,Bool.false_or,beq_iff_eq]
        rw [← fits]
        by_cases same : (a.arg 6).tag = t
        · simpa [same] using h
        · simpa [same,Ne.symm same] using h
      · simp [eq]
    · rfl

def available (mode : Mode) (mask : Nat) : Expr → Bool
  | .ret i => mask.testBit i
  | .select cond y n =>
    available mode mask cond &&
      match mode.selects cond with
      | some true => available mode mask y
      | some false => available mode mask n
      | none => available mode mask y && available mode mask n
  | .someValue x | .present x | .field _ x | .length x | .firstOracle x
  | .result x | .zeroResult x | .logTwo x | .rounded x | .u32 x => available mode mask x
  | .add x y | .mul x y | .quotient x y | .sub x y | .shl x y | .idx x y
  | .width x y | .remaining x y | .generator x y | .pair x y | .prepend x y
  | .saturated x y | .unequal x y | .ge x y => available mode mask x && available mode mask y
  | _ => true

def required (mode : Mode) (mask : Nat) : Expr → Bool
  | .zeroResult x => mode.alwaysEnabled || available mode mask x
  | x => available mode mask x

def Loaded (mask : Nat) (j : Journal α) : Prop :=
  ∀ i, mask.testBit i = true → ∃ v, j i = some v

def Possible (possible : Nat) (j : Journal α) : Prop :=
  ∀ i v, j i = some v → possible.testBit i = true

theorem Mode.chosen (fits : mode.holds a) {e : Expr} {b : Bool}
    (test : mode.selects e = some b) : ((value model a j e).tag == 1) = b := by
  unfold Mode.selects at test
  split at test
  · cases test; exact fits
  · contradiction

theorem exists_result (loaded : Loaded mask j) (fits : mode.holds a)
    {e : Expr} (ok : available mode mask e = true) : Ready model a j e := by
  induction e with
  | ret i => exact loaded i ok
  | select cond y n ih iy ino =>
    rw [available,Bool.and_eq_true] at ok
    rw [Ready]
    refine ⟨ih ok.1,?_⟩
    have arms := ok.2
    cases h : mode.selects cond with
    | none =>
      rw [h] at arms
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp arms
      split
      · exact iy l
      · exact ino r
    | some b =>
      have flag := Mode.chosen (model := model) (j := j) fits h
      rw [h] at arms
      cases b
      · rw [ite_eq_right (beq_eq_false_iff_ne.mp flag)]
        exact ino arms
      · rw [ite_eq_left (beq_iff_eq.mp flag)]
        exact iy arms
  | someValue _ ih | present _ ih | field _ _ ih | length _ ih | firstOracle _ ih
  | result _ ih | zeroResult _ ih | logTwo _ ih | rounded _ ih | u32 _ ih =>
    exact ih ok
  | add _ _ ix iy | mul _ _ ix iy | quotient _ _ ix iy | sub _ _ ix iy
  | shl _ _ ix iy | idx _ _ ix iy | width _ _ ix iy | remaining _ _ ix iy
  | generator _ _ ix iy | pair _ _ ix iy | prepend _ _ ix iy | saturated _ _ ix iy
  | unequal _ _ ix iy | ge _ _ ix iy =>
    rw [available,Bool.and_eq_true] at ok
    exact ⟨ix ok.1,iy ok.2⟩
  | _ => exact trivial

def subset (s t : Nat) := (s &&& t) == s

theorem included {s t : Nat} (h : subset s t = true) {i : Nat} (hs : s.testBit i = true) :
    t.testBit i = true := by
  have p := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp h)
  simpa only [Nat.testBit_and,hs,Bool.true_and] using p

theorem Loaded.restrict {s : Nat} (h : Loaded mask j)
    (sub : subset s mask = true) : Loaded s j :=
  fun i hi => h i (included sub hi)

theorem Possible.enlarge {p : Nat} (h : Possible possible j)
    (sub : subset possible p = true) : Possible p j :=
  fun i v hi => included sub (h i v hi)

def push (m : Method) (mask l : Nat) : Nat :=
  if (m.sites l).once then mask ||| 2^l else mask

theorem Loaded.pushed (h : Loaded mask j) (m : Method) (r : SiteRef) (c : Call α) :
    Loaded (push m mask r.letter) (record m j r c) := by
  intro i hi
  by_cases eq : (m.sites r.letter).once = true
  · simp only [push,eq,ite_true,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq] at hi
    by_cases same : i = r.letter
    · exact ⟨c.out,by simp [record,same,eq]⟩
    · simpa [record,same] using h i (hi.resolve_right (Ne.symm same))
  · simpa [record,eq] using h i (by simpa [push,eq] using hi)

theorem Possible.pushed (h : Possible possible j) (m : Method) (r : SiteRef) (c : Call α) :
    Possible (push m possible r.letter) (record m j r c) := by
  intro i v hi
  rw [record] at hi
  split at hi
  · next w =>
    obtain ⟨observed,e⟩ := Bool.and_eq_true_iff.mp w
    simp [push,observed,beq_iff_eq.mp e]
  · have written := h i v hi
    unfold push
    split <;> simp [written]

structure Point where
  need : Need
  definite : Nat
  possible : Nat

abbrev Facts := Nat → Point

def decode (tags definite possible : Nat) : Facts := fun i =>
  ⟨(unpack tags i).need, (definite >>> (64*i)) % 2^64, (possible >>> (64*i)) % 2^64⟩

def sufficient (m : Method) (mode : Mode) (src : Point) (l : Nat) : Bool :=
  (!(m.sites l).once || !src.possible.testBit l) &&
    (m.sites l).operands.all (fun es => es.all (required mode src.definite))

def transfers (a b : Point) (m : Method) (mode : Mode) : Action → Bool
  | .visit l | .predicate l _ | .call l _ =>
    sufficient m mode a l && subset b.definite (push m a.definite l) &&
      subset (push m a.possible l) b.possible
  | _ => subset b.definite a.definite && subset a.possible b.possible

def validate (m : Method) (mode : Mode) (facts : Facts) (e : Edge) : Bool :=
  let x := facts e.src
  let y := facts e.dst
  let t := back true y.need e.act
  let f := back false y.need e.act
  t.weaker x.need && f.weaker x.need &&
    ((t == .never && f == .never) || !x.possible.testBit 0 ||
      (y.possible.testBit 0 && transfers x y m mode e.act))

def checkData (m : Method) (code : Graph) (mode : Mode) (facts : Facts) : Bool :=
  (facts 1).definite == 0 && (facts 1).possible.testBit 0 && (facts 0).need == .any &&
    (narrow code m.tests mode.keep).all (validate m mode facts)

/-- A second, unconditional analysis of the original block entries.
Every observed switch operand has been initialized even without using
return status or the outcome of earlier tests. -/
def masks (words : Nat) (pc : Nat) : Nat := (words >>> (64*pc)) % 2^64

def written (m : Method) (mask : Nat) : Instruction → Nat
  | .visit ref | .invoke ref _ _ _ => push m mask ref.letter
  | _ => mask

def progress (m : Method) (entry : Nat → Nat) (b : Block) :=
  let mask := b.instructions.foldl (written m) (entry (b.number+1))
  match b.endOp.exits m.checked with
  | .stop => true
  | .goto dst => subset (entry dst) mask
  | .choose arms =>
    arms.all fun a => subset (entry a.dst) mask &&
      (checks m b a.dst).all (fun g => available .all mask g.expr)

def checkTests (m : Method) (entry : Nat → Nat) : Bool :=
  entry 1 == 0 && m.blocks.all (progress m entry)

def Stable (m : Method) (code : Graph) : Prop :=
  (∃ entry, checkTests m entry = true) ∧
    ((∃ facts, checkData m code .all facts = true) ∨
     (∃ t, ∀ yes : Bool, ∃ facts, checkData m code (.split t yes) facts = true))

end
end FormalProof4FHE.HasteBoots.HayateRustDataFlow
