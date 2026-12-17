module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTape
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderRows

@[expose] public section
/-! Transfer the public response rule using the stage at the selected parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRows
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeMaskStage (Init)
open WhirHonestNativePairedWire (replaceRows)
open WhirStageReader (Spec Package make stages)
open WhirRootRegistration (packets)
open WhirPbsPlacement (package Fits)
open WhirPbsRelation (Claim)
open WhirPbsCompiler (Layout)
open WhirLookupRegistration (Setup)
open WhirLiftTerminal (Stage jobs)
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)
open WhirMultiplicity (publicData)
open WhirHonestParentReplay (agrees)
open WhirHonestParentRegistry (compiled)
open WhirHonestDecoderCase (specialize)
open WhirAuxFork (Parent)
noncomputable section

variable {br ks : Setup} {n m k pl pk : ℕ} {l : Spec pl 186} {z : Spec pk 25}
    (p : Package l z br ks n m k) (f g : Init) (x : Claim) (layout : Layout m x.n)

theorem placed (room : Fits p x layout) :
    make (package (replaceRows p f g) x layout room) = make (package p x layout room) :=
  WhirHonestNativePairedWire.same (package p x layout room) f g

def rows (ctx : Digest) (s : Parent → Stage br ks n m k) :=
  publicData ctx (registered (design (jobs s)))

theorem agree (ctx : Digest) (s t : Parent → Stage br ks n m k) (a : Parent)
    (h : s a = t a) : agrees (rows ctx s) (rows ctx t) a := by
  simp only [agrees,rows,publicData,registered,design,jobs,h,and_self]

variable (y : WhirPbsCase.Request) (a : Parent)
local notation "C" => WhirPbsCase.build y

theorem frozen (s : Parent → Stage (C).br (C).ks (C).n (C).m (C).k)
    (h : make (packets (C).reg a) = s a) :
    agrees (compiled (specialize y a)) (rows (C).ctx s) a := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := WhirHonestDecoderRows.same y a
  obtain ⟨e₀,e₁,e₂,e₃⟩ := agree (C).ctx (stages (C).l (C).z (packets (C).reg)) s a h
  exact ⟨h₀.trans e₀,h₁.trans e₁,h₂.trans e₂,h₃.trans e₃⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRows
