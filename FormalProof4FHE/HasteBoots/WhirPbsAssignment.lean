module
public import FormalProof4FHE.HasteBoots.WhirPbsHonest

@[expose] public section
/-! Specialize the compiled verifier to an honest assignment. Every PBS
row vanishes at its actual position, independently of the other equations. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsAssignment
open WhirPbsHonest (Wiring honest solved)
open WhirPbsWord (memory correct)
open WhirPbsPlacement (Fits Available pos at_position present)
open WhirPbsRelation (Claim circuit result)
open WhirPbsCompiler (compile)
open WhirPbsCase (Request build)
open WhirRootRegistration (root packets)
open WhirAuxFork (Parent)
open WhirOtp (Memory)
open WhirLogSelection (Case)
open NativeRootMessage (Digest)
open WhirStageReader (check lift)
noncomputable section

structure Assignment where
  base : Case
  claim : Claim
  aux : Digest → Memory
  wiring : Digest → Wiring base.m claim.n
  room : ∀ d, Fits (base.reg.template d) claim (honest claim (aux d) (wiring d))
  free : ∀ d, Available (base.reg.template d).job (compile claim (honest claim (aux d) (wiring d)))

variable (v : Assignment) (a : Parent)

def request : Request :=
  ⟨v.base,v.claim,fun d => honest v.claim (v.aux d) (v.wiring d),v.room,v.free⟩

def block := compile v.claim ((request v).layout (root a))
def target := circuit (build (request v)) a
def pads := v.aux (root a)
def gates := memory (target v a) (pads v a)

def index : Fin (block v a).rows.length → Fin v.base.n :=
  let p := packets v.base.reg a
  pos p.job p.space (block v a) (v.room (root a))

theorem installed : WhirPbsEmit.Present (target v a) (block v a) := by
  let p := packets v.base.reg a
  exact present p.job p.space (check _ p.left.payload) (check _ p.right.payload)
    (lift p.left) (lift p.right) (block v a) (v.room (root a)) (v.free (root a))

theorem at_index (i : Fin (block v a).rows.length) :
    (target v a).equations (index v a i) = ((block v a).rows.get i).row := by
  let p := packets v.base.reg a
  exact at_position p.job p.space (check _ p.left.payload) (check _ p.right.payload)
    (lift p.left) (lift p.right) (block v a) (v.room (root a)) i

theorem zero {g : Memory} (ok : WhirGateCubic.Correct (target v a) (pads v a) g)
    (right : v.claim.output = result v.claim) (i : Fin (block v a).rows.length) :
    ((target v a).equations (index v a i)).value (pads v a) g = 0 := by
  rw [at_index]
  have h := solved v.claim (v.wiring (root a)) right ok (installed v a)
  exact h _ (List.get_mem (block v a).rows i)

def Outside (g : Memory) := ∀ j : Fin v.base.n, (¬ ∃ i, index v a i = j) →
  ((target v a).equations j).value (pads v a) g = 0

theorem valid_iff (g : Memory) :
    WhirRadixRows.Valid (target v a) (pads v a) g ↔
      v.claim.output = result v.claim ∧
      WhirGateCubic.Correct (target v a) (pads v a) g ∧ Outside v a g := by
  constructor
  · intro h
    exact ⟨WhirPbsRelation.correct h (WhirPbsCase.registered (request v) a),h.2,fun j _ => h.1 j⟩
  · rintro ⟨right,ok,h⟩
    refine ⟨?_,ok⟩
    intro j
    by_cases inside : ∃ i, index v a i = j
    · obtain ⟨i,rfl⟩ := inside
      exact zero v a ok right i
    · exact h j inside

theorem constructed :
    WhirRadixRows.Valid (target v a) (pads v a) (gates v a) ↔
      v.claim.output = result v.claim ∧ Outside v a (gates v a) := by
  rw [valid_iff,and_iff_right (show WhirGateCubic.Correct (target v a) (pads v a) (gates v a)
    from correct _ _)]

end
end FormalProof4FHE.HasteBoots.WhirPbsAssignment
