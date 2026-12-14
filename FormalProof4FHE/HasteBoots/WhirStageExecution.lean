module
public import FormalProof4FHE.HasteBoots.WhirStageWire
public import FormalProof4FHE.HasteBoots.WhirForkExecution

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageExecution
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirForkExecution (Check Passed next Series scalar sampled split returned)
open WhirGamma (chain completed firstTag secondTag)
open WhirLiftPhysical (tag)
open WhirStageTrial (betaTag)
open WhirRowSearch (multiLabel)
open WhirStageWire (Shape rows crosses rowFrame crossFrame)
open WhirSharedMachine (shared)
noncomputable section

variable (pr : Digest) (fuel : ℕ) {u : World} {log : List Observation} {r : ℕ}

def coefficients : (n : ℕ) → Input → Check (Series n)
  | 0, pre => .pure (some ⟨pre,Fin.elim0⟩)
  | n+1, pre =>
    next (scalar pr fuel multiLabel pre) fun x =>
    next (coefficients n x.1) fun t =>
    .pure (some ⟨t.post,Fin.cons x.2 t.xs⟩)

theorem chained {pre : Input} {out : Series r}
    (h : Passed u log (coefficients pr fuel r pre) out) :
    chain pr multiLabel (shared u) log out.post r pre out.xs := by
  induction r generalizing pre with
  | zero =>
    rw [coefficients] at h
    obtain rfl := returned h
    rw [chain]
  | succ n ih =>
    rw [coefficients] at h
    obtain ⟨x,hx,h⟩ := split h
    obtain ⟨t,ht,h⟩ := split h
    obtain rfl := returned h
    obtain ⟨f,st,eq,v,obs⟩ := sampled pr fuel hx
    rw [chain]
    refine ⟨f,st,x.1,eq,?_,obs,?_⟩
    · simpa using v
    · simpa using ih ht

structure Trace (r : ℕ) where
  gamma : Input × K
  beta : Input × K
  fold : Series r
  first : Input × K
  second : Input × K

variable {sh : Shape} (head : Input) (values : (rows sh).Val) (cross : (crosses sh).Val)
    (middle suffix : Input)

def run (r : ℕ) : Check (Trace r) :=
  next (scalar pr fuel tag (head ++ rowFrame sh values)) fun a =>
  next (scalar pr fuel betaTag (a.1 ++ crossFrame sh cross)) fun b =>
  next (coefficients pr fuel r (b.1 ++ middle)) fun t =>
  next (scalar pr fuel firstTag (t.post ++ suffix)) fun x =>
  next (scalar pr fuel secondTag x.1) fun y =>
  .pure (some ⟨a,b,t,x,y⟩)

theorem receipts {out : Trace r}
    (h : Passed u log (run pr fuel head values cross middle suffix r) out) :
    completed pr tag (head ++ rowFrame sh values) out.gamma.1 out.gamma.2 (shared u) log ∧
    completed pr betaTag (out.gamma.1 ++ crossFrame sh cross) out.beta.1 out.beta.2 (shared u) log ∧
    chain pr multiLabel (shared u) log out.fold.post r (out.beta.1 ++ middle) out.fold.xs ∧
    completed pr firstTag (out.fold.post ++ suffix) out.first.1 out.first.2 (shared u) log ∧
    completed pr secondTag out.first.1 out.second.1 out.second.2 (shared u) log := by
  unfold run at h
  obtain ⟨a,ha,h⟩ := split h
  obtain ⟨b,hb,h⟩ := split h
  obtain ⟨t,ht,h⟩ := split h
  obtain ⟨x,hx,h⟩ := split h
  obtain ⟨y,hy,h⟩ := split h
  obtain rfl := returned h
  exact ⟨sampled pr fuel ha,sampled pr fuel hb,chained pr fuel ht,
    sampled pr fuel hx,sampled pr fuel hy⟩

end
end FormalProof4FHE.HasteBoots.WhirStageExecution
