module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveEntry

@[expose] public section
/-! Only the root selected by the accepted commitment matters for lift extraction. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveSource
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirRootRegistration (Entry source root)
open WhirLookupRegistration (Setup)
open WhirLiftCache (Groups)
open WhirLiftFreeze (Result)
open WhirCausalVerifier (Report)
open WhirAuxFork (Parent)
noncomputable section

variable {s br ks : Setup} {g r gl gr rl rr n m k : ℕ}

private theorem localize {S R : Type} {step : S → OracleMachine.Command S R} {start : S}
    {q index : ℕ} {pr : Digest} {w : World} {comm : WhirCacheAgreement.Commitments}
    {c : WhirGkrLayout.Chain s n m} {d : WhirGkrTerminal.Data s} {z : WhirLiftSource.Lift c d}
    {a aux : WhirOtp.Memory} {x y : Digest → Entry s r} {groups : Digest → Groups g r}
    (eq : x (comm.roots 0) = y (comm.roots 0))
    (ok : Result (source x (fun p => groups p.aux)) pr step start q index w comm c d z a aux) :
    Result (source y (fun p => groups p.aux)) pr step start q index w comm c d z a aux := by
  obtain ⟨p,first,last,path,hold⟩ := ok
  refine ⟨p,first,last,path,?_⟩
  have same : x p.aux = y p.aux := by rw [← path.2.1,eq]
  simp only [source,same] at hold ⊢
  exact hold

theorem transfer [NeZero k] {pow18 : Bool} {pr ctx : Digest} {q fuel attempts index : ℕ}
    {stages : Parent → WhirLiftTerminal.Stage br ks n m k}
    {prog : OracleProgram.Program (Option (WhirForkVerifier.Result k))}
    {w : World} {a : Parent} {p : WhirForkVerifier.Wire k} {o : WhirForkVerifier.Output k}
    {l l' : Digest → Entry br rl} {r r' : Digest → Entry ks rr}
    {lg : Digest → Groups gl rl} {rg : Digest → Groups gr rr}
    (hl : l (root a) = l' (root a)) (hr : r (root a) = r' (root a))
    (ok : Report (index := index) pow18 pr q fuel attempts stages ctx
      (source l (fun par => lg par.aux)) (source r (fun par => rg par.aux)) prog w a p o) :
    Report (index := index) pow18 pr q fuel attempts stages ctx
      (source l' (fun par => lg par.aux)) (source r' (fun par => rg par.aux)) prog w a p o := by
  obtain ⟨seen,b,d,metadata,e,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,left,right⟩ := ok
  exact ⟨seen,b,d,metadata,e,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,
    localize (groups := lg) hl left,localize (groups := rg) hr right⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveSource
