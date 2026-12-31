module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryInput

@[expose] public section
/-! The release dimension guard is equivalent to the vector
verifier's preflight for both registered schedules. This result does
not require well-sized authentication vectors. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
open HayateDesign NativeFields
open HayateGoldSix (K)
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Library.JointVM (Inputs Work)
open Model (P Slot Atom stageAt fields digest round elements vector points pair)
set_option maxRecDepth 36000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Library.Release
variable {a : Setup} {j k : Fin 6} {n i d : ℕ} {w : Fin 1024}
    {c : Vectors.Claim w} {u : Vectors.Authentication}
    {h t : Cursor} {api : Backend} {f : Feed} {rest : SetupTail} {role : Bool}

theorem shape_iff :
    (load a role rest api c u).checked ↔ shape a role c u := by
  let b := load a role rest api c u
  have aux : b.checked ↔ b.point.len = (b.stage 0).width.log2 ∧
      b.answers.len = JointVM.product b ∧ b.base.len = b.groups.len ∧
      b.roots.len = b.size ∧ b.last.len = (b.stage b.links).width ∧
      u.extensions.val.map Rust.Round.sizes = lengths role := by
    rw [← all (a := a) (rest := rest) (api := api) (c := c)]
    change b.checked ↔ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ b.size = b.links ∧ (∀ i < b.limit, b.checkAt i)
    rw [Inputs.checked]
    constructor
    · rintro ⟨p,d,g,k,l,v,each⟩
      exact ⟨p,d,g,l.trans k.symm,v,k,each⟩
    rintro ⟨p,d,g,l,v,k,each⟩
    exact ⟨p,d,g,k,l.trans k,v,each⟩
  rw [aux]
  unfold b
  change c.point.length = _ ∧ u.answers.val.length =
    (stage (stageNumber role 0)).samples * c.targets.length ∧ _ ↔ _
  rw [c.size,shape]
  cases role
  · simp only [Bool.false_eq_true,ite_false,Vectors.preflight_iff,(tables a).1]
    rfl
  simp only [ite_true,Vectors.preflight_iff,(tables a).2]
  rfl

theorem entry (srv : Service (Atom a) Cursor) :
    let b := load a role rest api c u
    (JointVM.program srv).guard (b.entry h) (shape a role c u) (b.before 73 h) := by
  intro b
  refine Code.guard.change ?_ (shape_iff (rest := rest) (api := api))
  apply JointVM.checked
  · change (stage (stageNumber role 0)).K ≠ 0
    cases role <;> decide +kernel
  · change c.targets.length ≠ 0
    rw [c.size]; omega
  · change HayateSwitch.Source.links role < 2^64
    cases role <;> decide
  · exact Vectors.safe_mul (stageNumber role 0) c
  intro i _
  change (2:ℕ)^depth (stageNumber role (1+i)) ≠ 0
  positivity

structure Valid (b : Inputs (Atom a)) : Prop where
  checked : b.checked
  fit : b.links+1 < 2^64

theorem valid (ok : shape a role c u) : Valid (load a role rest api c u) := by
  refine ⟨shape_iff.mpr ok,?_⟩
  change HayateSwitch.Source.links role+1 < 2^64
  cases role <;> decide

theorem Valid.length {b : Inputs (Atom a)} (v : Valid b) :
    b.size = b.links ∧ b.roots.len = b.links := ⟨v.checked.2.2.2.1,v.checked.2.2.2.2.1⟩

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
