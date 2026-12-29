module
public import FormalProof4FHE.HasteBoots.HayateRustCalls

@[expose] public section
/-!
# Necessary tests on a successful path

A certificate lists a sequence of branch guards that must have fired.
Its position may increase only on the corresponding edge. The backward
return condition excludes paths that are guaranteed to return an error.
In particular, a failed guard cannot simply be dropped at a later join.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRequire

open HayateRustFlow HayateRustCalls

def hit (tests : List Guard) (js : List Nat) (i : Nat) (e : Edge) : Bool :=
  match js[i]? with
  | none => false
  | some n => match tests[n]? with
    | none => false
    | some g => g.applies e

def follows (tests : List Guard) (js : List Nat) (mark : Table) (e : Edge) (b : Bool) :=
  let p := mark e.src
  let q := mark e.dst
  let u := back b q.need e.act
  u == .never || (u.weaker p.need &&
    (decide (q.pos ≤ p.pos) || (q.pos == p.pos+1 && hit tests js p.pos e)))

def test (code : Graph) (guards : List Guard) (js : List Nat) (mark : Table) :=
  (mark 1).pos == 0 && (mark 0).need == .any && (mark 0).pos == js.length &&
    code.all (fun e => follows guards js mark e true && follows guards js mark e false)

variable {α : Type} {code : Graph} {guards : List Guard} {js : List Nat}
  {mark : Table} {f : Guard → Bool} {i : Nat} {s : Store} {xs : List (Event α)}

theorem required (cert : test code guards js mark = true)
    (path : Path (narrow code guards f) i s xs) :
    (mark i).need.holds s ∧
    ∀ k n g, (mark i).pos ≤ k → js[k]? = some n → guards[n]? = some g → f g = true := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at cert
  induction path with
  | halt =>
    rw [cert.1.1.2,cert.1.2]
    refine ⟨trivial,?_⟩
    intro k n g le he
    rw [List.getElem?_eq_none le] at he
    contradiction
  | @step e _ _ b _ mem yes _ ih =>
    obtain ⟨member,enabled⟩ := List.mem_filter.mp mem
    have guard : follows guards js mark e b = true := by
      cases b
      · exact (cert.2 e member).2
      · exact (cert.2 e member).1
    have next := backward yes ih.1
    simp only [follows,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at guard
    rcases guard with bad|⟨le,step⟩
    · rw [bad] at next
      contradiction
    refine ⟨Need.implies le next,?_⟩
    intro k n g hk el atg
    by_cases h : (mark e.dst).pos ≤ k
    · exact ih.2 k n g h el atg
    rcases step with h'|⟨eq,fire⟩
    · omega
    have pos : (mark e.src).pos = k := by omega
    rw [pos] at fire
    simp only [hit,el,atg] at fire
    have good := List.all_eq_true.mp enabled g (List.mem_of_getElem? atg)
    simpa only [fire,Bool.not_true,Bool.false_or] using good

theorem reached (cert : test code guards js mark = true)
    (path : Accepts (narrow code guards f) xs) :
    ∀ n ∈ js, ∀ g, guards[n]? = some g → f g = true := by
  intro n mem g get
  obtain ⟨k,eq⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,run⟩ := path
  have start : (mark 1).pos = 0 := by
    simp only [test,Bool.and_eq_true,beq_iff_eq] at cert
    exact cert.1.1.1
  exact (required cert run).2 k n g (by omega) eq get


def prune (g : Graph) (mask : Nat) :=
  g.filter fun e => mask.testBit e.src

def closed (g : Graph) (mask : Nat) :=
  mask.testBit 1 && g.all fun e => !mask.testBit e.src || mask.testBit e.dst

theorem trim (ok : closed code i = true) (h : Accepts code xs) :
    Accepts (prune code i) xs := by
  obtain ⟨s,run⟩ := h
  simp only [closed,Bool.and_eq_true,List.all_eq_true] at ok
  refine ⟨s,?_⟩
  suffices aux : ∀ {pc st} {t : List (Event α)}, Path code pc st t →
      i.testBit pc = true → Path (prune code i) pc st t from aux run ok.1
  intro pc st t path
  induction path with
  | halt => exact fun _ => .halt _
  | @step e s t b v mem guard _ ih =>
    intro visited
    have dest := ok.2 _ mem
    simp only [visited,Bool.not_true,Bool.false_or] at dest
    exact .step b v (List.mem_filter.mpr ⟨mem,visited⟩) guard (ih dest)

end FormalProof4FHE.HasteBoots.HayateRustRequire
