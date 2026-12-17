module
public import FormalProof4FHE.HasteBoots.WhirHonestParentChecked

@[expose] public section
/-! Reuse the compiled rows at the actual parent. Preserve both the verifier result and its ordered oracle log. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentReuse
open InputIndexedOracle NativeTranscript
open WhirHonestStreamProfile (Profile Choice)
open WhirHonestStreamDesign (Request prepare)
open WhirHonestStreamEightyGame (rows)
open WhirHonestParentRegistry (Entry data)
open WhirHonestParentReplay (resume respond agrees same)
open WhirHonestParentSubmission (read)
open WhirHonestParentChoice (boot)
open WhirHonestParentPrice (bound)
open WhirHonestParentCase (decode)
open WhirFixedAssignment (compiled Fixed)
open WhirHonestAdaptivePlan (value result)
open WhirHonestOuterRun (core)
open WhirHonestParentChecked (initial verify finish)
open WhirSharedMachine (shared)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire)
open WhirForkExecution (next)
noncomputable section

variable {r : Profile} (parse : Input → Option WhirPbsCase.Request) (fuel : ℕ)
  (a : Request) (w : World) (f : Fixed) (s : Choice r) (b : Parent) (v : Wire r.k)
  (e : Entry r)

set_option maxHeartbeats 1200000 in
theorem replay (small : rows a.table) (collect : value (prepare a) w = some f)
    (stages : decode r (WhirHonestParentChecked.staged (compiled f)) = some s) (hf : s.fuel = fuel)
    (parent : let _ := r.nz; value (boot r.d s) w = some (b,v))
    (source : read r parse b = some e) (claim : e.request.claim = a.table.design.claim)
    (matchRows : let _ := r.nz; agrees (data e) (WhirHonestParentChoice.data (data e) s) b)
    (q : ℕ) :
    let _ := r.nz
    (OracleProgram.run (verify r parse fuel a) (shared w)).run =
      (OracleProgram.run (OracleProgram.bind (prepare a)
        (fun _ => core r.pow18 r.d r.ctx q s)) (shared w)).run := by
  let _ := r.nz
  dsimp only at parent matchRows ⊢
  have ctx := (WhirHonestParentRegistry.binding e b).1
  have eq : core r.pow18 r.d r.ctx q s =
      WhirHonestParentKernel.run r.pow18 r.d (WhirHonestParentChoice.data (data e) s)
        bound fuel (boot r.d s) := by
    rw [← ctx]
    exact WhirHonestParentChoice.compiled _ _ _ _ _ s hf
  have he : finish r parse fuel a (some (b,v)) =
      resume r.pow18 r.d (WhirHonestParentChoice.data (data e) s) bound fuel (some (b,v)) := by
    rw [finish,source]
    simp only [ite_eq_left claim,resume]
    exact same _ _ _ _ _ _ _ _ matchRows
  unfold value at collect parent
  rw [eq,WhirHonestParentReplay.split]
  unfold verify initial
  rw [ite_eq_left small]
  simp only [next,OracleProgram.run_bind,ObservationReplay.run_bind,collect,stages,
    ite_eq_left hf,parent,he,List.append_assoc]

end
end FormalProof4FHE.HasteBoots.WhirHonestParentReuse
