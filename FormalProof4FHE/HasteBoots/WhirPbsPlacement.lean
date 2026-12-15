module
public import FormalProof4FHE.HasteBoots.WhirPbsCompiler

@[expose] public section
/-! Reserve the suffix after the right mask for application rows.
Gates after the final GKR layer survive installation as well. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsPlacement
open WhirPbsEmit (Block Present patch)
open WhirPbsCompiler (compile Layout)
open WhirPbsRelation (Claim Registered)
open WhirAuxBuilder (patchedGate patchedRow install gate)
open WhirStageAllocation (Mask Space rightSlot leftSlot build)
open WhirTerminalMachine (Job)
open WhirTerminalCircuit (built)
open WhirGkrCircuit (full spec design)
open WhirLiftTerminal (fill)
open WhirLiftSource (Lift)
open WhirLookupLayout (slots)
open WhirMultiplicity (circuit)
open WhirLookupRegistration (Setup)
noncomputable section

variable {br ks : Setup} {n m k : ℕ} (j : Job br ks n m k) (s : Space j)
    (a b : Mask) (left : Lift j.layout.plan.left j.layout.left.data)
    (right : Lift j.layout.plan.right j.layout.right.data)

def assembled := circuit (spec (built (fill (build j s a b left right)).layout))

theorem row (i : Fin n) (afterMask : rightSlot j s < i) :
    (assembled j s a b left right).equations i = j.layout.plan.template.equations i := by
  let d := build j s a b left right
  have before := WhirStageAllocation.separate j s
  have gap : WhirStageLedger.Gap d i := .inr
    ((s.rightStart.trans_le (Nat.le_add_right _ _)).trans afterMask)
  have fresh : ¬ ∃ t, d.pos t = i := by
    rintro ⟨t,rfl⟩
    cases t with
    | inl x => exact ((WhirStageAllocation.beforeLeft j s x).trans before).asymm afterMask
    | inr x => exact (WhirStageAllocation.beforeRight j s x).asymm afterMask
  unfold assembled
  rw [WhirStageLedger.installed d i gap fresh]
  change (WhirStageAllocation.row j s a b i).row = _
  rw [WhirStageAllocation.row,ite_eq_right (before.trans afterMask).ne',
    ite_eq_right afterMask.ne']

def gateEnd := j.layout.plan.right.stage.loc.gateBase + 5*slots ks.keys +
  3*(ks.layers*slots ks.keys)

theorem mul (i : Fin (m+1)) (afterGkr : gateEnd j ≤ i.val) :
    (assembled j s a b left right).gates i = j.layout.plan.template.gates i := by
  let p := built (fill (build j s a b left right)).layout
  have free : ¬ ∃ t, ((full p).mul t).idx = i := by
    have order := j.layout.plan.gates
    unfold gateEnd at afterGkr
    rintro ⟨(⟨u,v⟩|⟨u,v⟩)|(u|u),eq⟩
    all_goals have e := congrArg Fin.val eq
    · have hu := u.isLt
      have hv := v.isLt
      change j.layout.plan.left.stage.loc.gateBase + 5*u.val + v.val = i.val at e
      omega
    · have hu := u.isLt
      have hv := v.isLt
      change j.layout.plan.right.stage.loc.gateBase + 5*u.val + v.val = i.val at e
      omega
    · have bound := (WhirGkrLayout.gateRange j.layout.plan.left u).2
      change (WhirGkrLayout.gateAt j.layout.plan.left u).val = i.val at e
      omega
    · have bound := (WhirGkrLayout.gateRange j.layout.plan.right u).2
      change (WhirGkrLayout.gateAt j.layout.plan.right u).val = i.val at e
      omega
  change (patchedGate (full p) (WhirTopCircuit.base (design p)) i).row = _
  rw [patchedGate,Function.extend_apply' _ _ _ free]
  rfl

variable (block : Block m) (space : (rightSlot j s).val + 1 + block.rows.length ≤ n)

def pos (i : Fin block.rows.length) : Fin n :=
  ⟨(rightSlot j s).val + 1 + i.val,by omega⟩

def write : Job br ks n m k :=
  let p := j.layout.plan
  let t := (install (patch block (pos j s block space)) (WhirTopCircuit.base (design p))).template
  ⟨⟨{p with template := t},j.layout.left,j.layout.right⟩,j.left,j.right⟩

def reserve : Space (write j s block space) :=
  ⟨s.left,s.right,s.leftStart,s.rightStart,s.leftEnd,s.rightEnd⟩

def place := assembled (write j s block space) (reserve j s block space) a b left right

def Available :=
  Function.Injective (fun i : Fin block.mul.length => (block.mul.get i).idx) ∧
  ∀ p ∈ block.mul, gateEnd j ≤ p.idx.val

theorem at_position (i : Fin block.rows.length) :
    (place j s a b left right block space).equations (pos j s block space i) =
      (block.rows.get i).row := by
  have after : rightSlot j s < pos j s block space i := Nat.lt_add_right _ (Nat.lt_succ_self _)
  unfold place
  rw [row (write j s block space) (reserve j s block space) a b left right _ after]
  change (patchedRow (patch block (pos j s block space))
    (WhirTopCircuit.base (design j.layout.plan))
    ((patch block (pos j s block space)).pos i)).row = _
  have inj : Function.Injective (pos j s block space) :=
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have inj' : Function.Injective (patch block (pos j s block space)).pos := inj
  rw [patchedRow,inj'.extend_apply]
  rfl

theorem present (ok : Available j block) :
    Present (place j s a b left right block space) block := by
  constructor
  · intro p hp
    have after := ok.2 p hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    unfold place
    rw [mul (write j s block space) (reserve j s block space) a b left right _ after]
    change (patchedGate (patch block (pos j s block space))
      (WhirTopCircuit.base (design j.layout.plan))
      ((patch block (pos j s block space)).mul i).idx).row = _
    have inj : Function.Injective (fun i => ((patch block (pos j s block space)).mul i).idx) :=
      ok.1
    rw [patchedGate,inj.extend_apply]
    rfl
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨pos j s block space i,at_position j s a b left right block space i⟩

theorem registered (x : Claim) (layout : Layout m x.n)
    (room : (rightSlot j s).val + 1 + (compile x layout).rows.length ≤ n)
    (ok : Available j (compile x layout)) :
    Registered (place j s a b left right (compile x layout) room) x :=
  WhirPbsCompiler.registered (present j s a b left right _ room ok)

open WhirStageReader (Package Spec make)

variable {pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pkg : Package l z br ks n m k) (x : Claim) (layout : Layout m x.n)

def Fits := (rightSlot pkg.job pkg.space).val + 1 + (compile x layout).rows.length ≤ n

def package (room : Fits pkg x layout) : Package l z br ks n m k :=
  ⟨write pkg.job pkg.space (compile x layout) room,reserve pkg.job pkg.space (compile x layout) room,
    pkg.leftWidth,pkg.rightWidth,pkg.left,pkg.right⟩

theorem package_registered (room : Fits pkg x layout)
    (ok : Available pkg.job (compile x layout)) :
    Registered (circuit (spec (built (fill (make (package pkg x layout room))).layout))) x :=
  registered pkg.job pkg.space (WhirStageReader.check _ pkg.left.payload)
    (WhirStageReader.check _ pkg.right.payload) (WhirStageReader.lift pkg.left)
    (WhirStageReader.lift pkg.right) x layout room ok

end
end FormalProof4FHE.HasteBoots.WhirPbsPlacement
