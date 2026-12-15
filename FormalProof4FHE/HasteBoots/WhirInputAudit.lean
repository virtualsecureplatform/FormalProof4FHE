module
public import FormalProof4FHE.HasteBoots.WhirTableInput

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirInputAudit
noncomputable section
open WhirStageReader (Spec planAt)
open WhirMainStages (Machine)
open WhirRootRegistration (Registry packets)
open WhirTableWire (Layout layout Payload wire group_limit)
open WhirAuxFork (Parent)
open scoped Classical
open MeasureTheory
open WhirLookupRegistration (Setup)
variable {br ks : Setup} {n m k gl gr rl rr : ℕ}

open InputIndexedOracle NativeTranscript
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkVerifier (Wire Output)

open WhirRepresentative (step)
variable {index pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel attempts : ℕ)
    (mode : Prelude br ks index k) (reg : Registry l z br ks n m k) (ctx : Digest)
    (u : WhirTableInput.Side gl) (v : WhirTableInput.Side gr)

variable (x y : Machine k q) (lc rc : Digest)

open WhirRootRegistration (root)
open WhirForkExecution (Check)
open WhirPacketMass (logOf)
open WhirPreludeCases (tape)


open WhirWireAudit (prog Report)
open WhirTableInput (passes parsed groups payload)
open WhirSharedMachine (shared)
open WhirForkVerifier (Result)

def allow (rl rr : ℕ) (a : Parent) := passes u rl (root a) && passes v rr (root a)

def screen (f : Parent → Bool) (c : Check (Result k)) : Check (Result k) :=
  OracleProgram.bind c fun b => .pure (b.filter fun out => f out.1)

omit [NeZero k] in
theorem screened (f : Parent → Bool) (c : Check (Result k)) (w : World) :
    (OracleProgram.run (screen f c) (shared w)).run =
      let old := (OracleProgram.run c (shared w)).run
      (old.1.filter (fun out => f out.1),old.2) := by
  rw [screen,OracleProgram.run_bind,ObservationReplay.run_bind]
  simp only [show ∀ b : Option (Result k), (OracleProgram.run (.pure b) (shared w)).run = (b,[])
    from fun _ => rfl,List.append_nil]

def base (hl : 0 < gl) (hr : 0 < gr) :=
  WhirFinishedAudit.verifier l z pow18 pr q fuel attempts mode reg ctx
    (groups u rl hl) (groups v rr hr) x y lc rc (payload u rl hl) (payload v rr hr)

def verifier : Check (Result k) :=
  if h : 0 < gl ∧ 0 < gr then
    screen (allow u v rl rr)
      (base l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc h.1 h.2)
  else .pure none

theorem accepted (w : World) (b : Result k) :
    (OracleProgram.run (verifier l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc)
      (shared w)).run.1 = some b ↔
    ∃ (hl : 0 < gl) (hr : 0 < gr),
      (OracleProgram.run (base l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc hl hr)
        (shared w)).run.1 = some b ∧ passes u rl (root b.1) = true ∧ passes v rr (root b.1) = true := by
  unfold verifier
  split
  next h =>
    rw [screened]
    simp only [Option.filter_eq_some_iff,allow,Bool.and_eq_true]
    exact ⟨fun hb => ⟨h.1,h.2,hb⟩,fun ⟨_,_,hb⟩ => hb⟩
  next h =>
    exact ⟨fun e => (by change (none : Option (Result k)) = some b at e; contradiction),
      fun ⟨hl,hr,_⟩ => (h ⟨hl,hr⟩).elim⟩

theorem calls (w : World) :
    (OracleProgram.run (verifier l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc)
      (shared w)).run.2.length ≤ 2*q := by
  unfold verifier
  split
  next h =>
    rw [screened]
    exact WhirFinishedAudit.calls l z pow18 pr q fuel attempts mode reg ctx
      (groups u rl h.1) (groups v rr h.2) x y lc rc (payload u rl h.1) (payload v rr h.2) w
  · exact Nat.zero_le _

theorem verified
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140)
    (fl : (planAt l pr).Admissible gl) (fr : (planAt z pr).Admissible gr) :
    ∃ exc : Set World, law exc ≤ 1 / 2^80 ∧
      ∀ w ∉ exc, ∀ a p (o : Output k),
        (OracleProgram.run (verifier l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc)
          (shared w)).run.1 = some (a,p,o) →
        ∃ (hl : passes u rl (root a) = true) (hr : passes v rr (root a) = true),
          let left := (parsed u rl (root a) hl).valid.nonempty
          let right := (parsed v rr (root a) hr).valid.nonempty
          let lhs := groups u rl left
          let rhs := groups v rr right
          let run := prog l z pow18 pr q fuel attempts mode reg ctx lhs rhs x y lc rc
            (payload u rl left) (payload v rr right)
          Report (index := index) l z pow18 pr q fuel attempts reg ctx lhs rhs run w a p o ∧
            WhirStageAudit.Pair l z pr fuel (packets reg) a w (history (step k) q run w).2 := by
  have acc := accepted l z pow18 pr q fuel attempts mode reg ctx u v x y lc rc
  by_cases good : ∃ d, passes u rl d = true ∧ passes v rr d = true
  · obtain ⟨d,hu,hv⟩ := good
    let L := parsed u rl d hu
    let R := parsed v rr d hv
    obtain ⟨exc,sz,sound⟩ := WhirFinishedAudit.verified l z pow18 pr q fuel attempts mode reg ctx
      (groups u rl L.valid.nonempty) (groups v rr R.valid.nonempty) x y lc rc
      (payload u rl L.valid.nonempty) (payload v rr R.valid.nonempty)
      hq hn (group_limit L l pr fl) (group_limit R z pr fr) fl.1 fr.1
    refine ⟨exc,sz,?_⟩
    intro w out a p o ok
    obtain ⟨_,_,run,hl,hr⟩ := (acc _ _).mp ok
    exact ⟨hl,hr,sound w out a p o run⟩
  · refine ⟨∅,by simp,?_⟩
    intro w _ a p o ok
    obtain ⟨_,_,_,hl,hr⟩ := (acc _ _).mp ok
    exact (good ⟨root a,hl,hr⟩).elim

end
end FormalProof4FHE.HasteBoots.WhirInputAudit
