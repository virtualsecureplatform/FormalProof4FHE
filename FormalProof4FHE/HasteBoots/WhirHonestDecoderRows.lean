module
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderCase

@[expose] public section
/-! Reuse the original public rows at the decoded parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDecoderRows
open WhirAuxFork (Parent)
open WhirPbsCase (Request build)
open WhirHonestDecoderCase (specialize)
open WhirHonestParentRegistry (compiled)
open WhirHonestParentReplay (agrees)
open WhirRootRegistration (packets root)
open WhirMultiplicity (publicData)
open WhirStageReader (stages)
open WhirGkrCircuit (registered)
open WhirTerminalMachine (design)
open WhirLiftTerminal (jobs)
noncomputable section

variable (y : Request) (b : Parent)

open WhirLogSelection (Case)
open WhirRootRegistration (Registry)

private abbrev Reg (c : Case) := Registry c.l c.z c.br c.ks c.n c.m c.k

private def rows (c : Case) (r : Reg c) :=
  publicData c.ctx (registered (design (jobs (stages c.l c.z (packets r)))))

private theorem localRows (c : Case) (r s : Reg c) (h : packets r b = packets s b) :
    agrees (rows c r) (rows c s) b := by
  simp only [agrees,rows,publicData,registered,design,jobs,stages,h,and_self]

private def original : Reg y.base :=
  ⟨fun d => WhirPbsPlacement.package (y.base.reg.template d) y.claim (y.layout d) (y.room d),
    y.base.reg.left,y.base.reg.right⟩

private def atRoot (c : Case) (r : Reg c) (a : Parent) : Reg c :=
  ⟨fun _ => r.template (root a),fun _ => r.left a,fun _ => r.right a⟩

private theorem eqPacket (c : Case) (r : Reg c) : packets (atRoot c r b) b = packets r b := by
  let p := r.template (root b)
  exact Eq.refl {p with left := {p.left with payload := r.left b}, right := {p.right with payload := r.right b}}

private theorem originalRows : compiled y = rows y.base (original y) := rfl

private theorem frozenReg : original (specialize y b) = atRoot y.base (original y) b :=
  Eq.refl (⟨fun _ => WhirPbsPlacement.package (y.base.reg.template (root b)) y.claim
    (y.layout (root b)) (y.room _),fun _ => y.base.reg.left b,fun _ => y.base.reg.right b⟩ : Reg y.base)

private theorem frozenRows : compiled (specialize y b) = rows y.base (atRoot y.base (original y) b) := by
  rw [originalRows,frozenReg]
  rfl

theorem same : @agrees y.base.n y.base.m y.base.k (compiled (specialize y b)) (compiled y) b := by
  rw [frozenRows,originalRows]
  exact localRows _ _ _ _ (eqPacket b y.base (original y))

open WhirHonestStreamProfile (profile)
open WhirHonestParentRegistry (Entry data)
open WhirHonestAdaptiveWire (wire)

theorem matchRows (hl : 0 < y.base.gl) (hr : 0 < y.base.gr)
    (shape : profile (build (specialize y b)) = profile y.base) :
    let _ := y.base.nz
    let e : Entry (profile y.base) := ⟨specialize y b,shape⟩
    agrees (data e) (WhirHonestParentChoice.data (data e) (wire (build y) hl hr)) b := by
  exact same y b

end
end FormalProof4FHE.HasteBoots.WhirHonestDecoderRows
