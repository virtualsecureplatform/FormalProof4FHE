module
public import FormalProof4FHE.HasteBoots.WhirHonestParentGame

@[expose] public section
/-! The external PBS statement must equal the claim compiled from the exact parent seed input. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentSubmission
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirPbsCase (Request build)
open WhirHonestStreamProfile (Profile profile)
open WhirHonestParentRegistry (Entry)
open WhirHonestParentGame (accepted correct)
open WhirHonestAdaptivePlan (value cost charge result)
open WhirHonestStreamTruth (canonical)
open WhirPbsRelation (Claim)
open WhirAuxFork (Parent key)
open WhirForkVerifier (Wire)
open scoped Classical
noncomputable section

variable (r : Profile) (parse : Input → Option Request) (fuel : ℕ)

def read (a : Parent) : Option (Entry r) := do
  let x ← parse (key r.d a)
  if h : profile (build x) = r then some ⟨x,h⟩ else none

abbrev Submission := Claim × Parent × Wire r.k

def accept (s : Submission r) (w : World) :=
  (∃ e, read r parse s.2.1 = some e ∧ e.request.claim = s.1) ∧
    accepted (read r parse) fuel s.2.1 s.2.2 w

def trueClaim (x : Claim) := x.output = WhirPbsRelation.result x ∧ canonical x

theorem statement (s : Submission r) (w : World) (yes : accept r parse fuel s w)
    (ok : correct (read r parse) s.2.1) : trueClaim s.1 := by
  obtain ⟨⟨e,he,eq⟩,_⟩ := yes
  obtain ⟨d,hd,good⟩ := ok
  cases Option.some.inj (he.symm.trans hd)
  rw [← eq]
  exact good

variable (p : Program (Submission r))

def forged : Set World := {w | cost p w ≤ 2^45 ∧
  accept r parse fuel (value p w) w ∧ ¬ trueClaim (value p w).1}

theorem sound (size : r.n ≤ 2^94) : law (forged r parse fuel p) ≤ 1 / 2^80 := by
  let project := OracleProgram.bind p fun s => .pure s.2
  refine (measure_mono ?_).trans (WhirHonestParentGame.sound (read r parse) fuel project size)
  rintro w ⟨le,yes,no⟩
  have eq : value project w = (value p w).2 := by
    unfold project
    rw [result]
    rfl
  refine ⟨?_,?_⟩
  · unfold project
    rw [charge]
    exact le
  · rw [eq]
    exact ⟨yes.2,fun ok => no (statement r parse fuel _ w yes ok)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestParentSubmission
