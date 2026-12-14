module
public import FormalProof4FHE.HasteBoots.WhirMuAnchor

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMuGate
open InputIndexedOracle NativeTranscript OracleProgram ObservationReplay
open NativeRootMessage (Digest)
open WhirStageReader (Spec Package Message pre stages)
open WhirSharedMachine (shared history)
open WhirForkExecution (Passed Check)
open WhirLookupRegistration (Setup Prelude rawBefore before Allowed monitored released)
open WhirPreludeCases (tape logs truthful)
open WhirAuxFork (Parent)
open WhirLocalMachine (enforce)
open WhirCausalVerifier (program)
open WhirForkVerifier (Wire Output)
open WhirRepresentative (step)
open scoped Classical
noncomputable section

variable {br ks : Setup} {pl pk rl rr n m k index : ℕ} {u : World} {log : List Observation}

open WhirMuAnchor (Anchor)
open WhirStageAudit (replay)
variable (l : Spec pl rl) (z : Spec pk rr) (pr : Digest) (fuel attempts : ℕ)
    (mode : Prelude br ks index k) (packets : Parent → Package l z br ks n m k)

def Pair (a : Parent) (w : World) (obs : List Observation) :=
  let pkg := packets a
  Anchor pr fuel w obs pkg.job.layout.plan.left.mu pkg.left.payload.head ∧
  Anchor pr fuel w obs pkg.job.layout.plan.right.mu pkg.right.payload.head

/-- This check consults the recorded responses only. A new query
absent from the prelude cannot be justified by the replay tape. -/
def test (obs : List Observation) :=
  ∀ a b, (run (rawBefore pr fuel attempts br ks mode) (shared (tape obs))).run.1 = some (a,b) →
    Pair l z pr fuel packets a (tape obs) obs

def audit : Prelude br ks index k :=
  { mode with gate := some fun obs =>
      (match mode.gate with | none => True | some f => f obs) ∧
        (test l z pr fuel attempts mode packets obs) }

theorem calls (w : World) :
    (run (before pr fuel attempts br ks (audit l z pr fuel attempts mode packets)) (shared w)).run.2 =
    (run (before pr fuel attempts br ks mode) (shared w)).run.2 := by
  simp only [before,audit,monitored]
  cases mode.gate <;> simp [monitored,rawBefore]

def Certificate :=
  ∀ obs ∈ logs (before pr fuel attempts br ks mode),
    test l z pr fuel attempts mode packets obs

theorem exactTest {a b} (ok : Passed u log (rawBefore pr fuel attempts br ks mode) (a,b))
    (check : test l z pr fuel attempts mode packets
      (run (rawBefore pr fuel attempts br ks mode) (shared u)).run.2) :
    Pair l z pr fuel packets a u log := by
  let p := rawBefore pr fuel attempts br ks mode
  let obs := (run p (shared u)).run.2
  have h : Agrees (shared u) obs := (run_replay p).truthful _
  have here : Passed u obs p (a,b) := ⟨ok.1,List.Sublist.refl _⟩
  obtain ⟨⟨x,y,lx,hl⟩,⟨r,s,lr,hr⟩⟩ := check a b ((replay h).mpr here).1
  have left := (replay h).mp hl
  have right := (replay h).mp hr
  exact ⟨⟨x,y,lx,left.1,left.2.trans ok.2⟩,⟨r,s,lr,right.1,right.2.trans ok.2⟩⟩

def Covers :=
  ∀ (w : World) (obs : List Observation) a b,
    Passed w obs (before pr fuel attempts br ks mode) (a,b) →
    Pair l z pr fuel packets a w obs

theorem observations (w : World) :
    (run (before pr fuel attempts br ks mode) (shared w)).run.2 =
      (run (rawBefore pr fuel attempts br ks mode) (shared w)).run.2 := by
  unfold before
  cases mode.gate <;> simp [monitored]

theorem certified (h : Certificate l z pr fuel attempts mode packets) :
    Covers l z pr fuel attempts mode packets := by
  intro w obs a b hit
  have raw := (released _ _ _ _ _ _ hit).2
  have m := WhirPreludeCases.success (p := before pr fuel attempts br ks mode) (w := w) hit.1
  rw [observations] at m
  exact exactTest l z pr fuel attempts mode packets raw (h _ m)

theorem complete (h : Covers l z pr fuel attempts mode packets) :
    Certificate l z pr fuel attempts mode packets := by
  intro obs mem a b eq
  obtain ⟨w,⟨x,y⟩,hw⟩ := (WhirPreludeCases.realized (p := before pr fuel attempts br ks mode)).mp mem
  have hit : Passed w obs (before pr fuel attempts br ks mode) (x,y) := by
    rw [Passed,hw]
    exact ⟨rfl,List.Sublist.refl _⟩
  have agree : Agrees (shared w) obs := by
    have good := (run_replay (before pr fuel attempts br ks mode)).truthful (shared w)
    rw [hw] at good
    exact good
  have localHit := (replay agree).mpr hit
  have same := (released _ _ _ _ _ _ localHit).2.1
  rw [eq] at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
  exact h _ _ _ _ localHit

theorem execution (w : World) :
    (run (before pr fuel attempts br ks (audit l z pr fuel attempts mode packets)) (shared w)).run =
      let raw := (run (before pr fuel attempts br ks mode) (shared w)).run
      (if test l z pr fuel attempts mode packets raw.2 then raw.1 else none,raw.2) := by
  apply Prod.ext
  · unfold before audit
    cases mode.gate <;> simp only [monitored,rawBefore,true_and]
    · rfl
    · split_ifs <;> first | rfl | tauto
  · exact calls l z pr fuel attempts mode packets w

theorem preserves (cert : Certificate l z pr fuel attempts mode packets) (w : World) :
    (run (before pr fuel attempts br ks (audit l z pr fuel attempts mode packets)) (shared w)).run =
      (run (before pr fuel attempts br ks mode) (shared w)).run := by
  rw [execution]
  refine Prod.ext ?_ rfl
  dsimp only
  cases h : (run (before pr fuel attempts br ks mode) (shared w)).run.1 with
  | none => simp
  | some x =>
    have pass := cert _ (WhirPreludeCases.success (p := before pr fuel attempts br ks mode) (w := w) h)
    rw [ite_eq_left pass]

theorem guarded (job : Parent → WhirTerminalMachine.Job br ks n m k) :
    Covers l z pr fuel attempts
      (enforce pr fuel attempts (WhirStageAudit.audit l z pr fuel attempts
        (audit l z pr fuel attempts mode packets) packets) job) packets := by
  intro w obs a b hit
  obtain ⟨allow,raw⟩ := released _ _ _ _ _ _ hit
  have h := ((WhirLocalMachine.condition _ _ _ _ _ _).mp allow).1
  exact exactTest l z pr fuel attempts mode packets raw h.1.2

section
variable (pow18 : Bool) [NeZero k] (q : ℕ) (ctx : Digest)

theorem accepted (h : Covers l z pr fuel attempts mode packets)
    (a : Parent) (p : Wire k) (o : Output k)
    (hit : (history (step k) q
      (program pow18 pr q fuel attempts mode (stages l z packets) ctx) u).1 =
      .inr (some (a,p,o))) :
    Pair l z pr fuel packets a u (history (step k) q
      (program pow18 pr q fuel attempts mode (stages l z packets) ctx) u).2 := by
  unfold program WhirMachineTransfer.original at hit
  have boot := (WhirForkVerifier.segment pr _ q _ fuel _ u a p o hit).1
  unfold WhirMultiplicity.prepare at boot
  obtain ⟨⟨x,b⟩,passed,ret⟩ := WhirForkExecution.split boot
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (WhirForkExecution.returned ret)
  exact h u _ _ b passed

end

open WhirRowSearch (streamKey)
open WhirGkrExecution (muTag)
open WhirForkExecution (scalar sampled)
open WhirMerkleCache (keys mem_keys)
open WhirGoldFour (K)

/-- Only lengths of exposed keys can locate a completed mu request. -/
def offsets (obs : List Observation) :=
  (keys obs).toFinset.image fun x => x.length - (streamKey pr muTag []).length

theorem size (obs : List Observation) : (offsets pr obs).card ≤ obs.length :=
  Finset.card_image_le.trans ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _))

def search (w : World) (obs : List Observation) (mu : K) (head : Input) :=
  ∃ i ∈ offsets pr obs,
    let reply := (run (scalar pr fuel muTag (head.take i)) (shared w)).run
    reply.1.map Prod.snd = some mu ∧ reply.2.Sublist obs

theorem search_iff (w : World) (obs : List Observation) (mu : K) (head : Input) :
    search pr fuel w obs mu head ↔ Anchor pr fuel w obs mu head := by
  constructor
  · rintro ⟨i,_,h,sub⟩
    obtain ⟨⟨ys,z⟩,eq,val⟩ := Option.map_eq_some_iff.mp h
    change z = mu at val
    subst z
    exact ⟨_,ys,List.take_prefix i head,eq,sub⟩
  · rintro ⟨xs,ys,h,pass⟩
    obtain ⟨f,st,done,_,inc⟩ := sampled pr fuel pass
    obtain ⟨o,mem,hit⟩ := List.any_eq_true.mp (WhirRowSearch.read pr muTag xs f (shared w) st _ done)
    refine ⟨xs.length,Finset.mem_image.mpr ⟨streamKey pr muTag xs,
      List.mem_toFinset.mpr ((mem_keys _ _).mpr (List.any_eq_true.mpr ⟨o,inc o mem,hit⟩)),?_⟩,?_⟩
    · rw [WhirRowReplay.key_length,Nat.add_sub_cancel]
    · rw [← List.prefix_iff_eq_take.mp h]
      exact ⟨by rw [pass.1]; rfl,pass.2⟩

def check (obs : List Observation) :=
  match (run (rawBefore pr fuel attempts br ks mode) (shared (tape obs))).run.1 with
  | none => True
  | some (a,_) =>
    let pkg := packets a
    search pr fuel (tape obs) obs pkg.job.layout.plan.left.mu pkg.left.payload.head ∧
    search pr fuel (tape obs) obs pkg.job.layout.plan.right.mu pkg.right.payload.head

theorem check_iff (obs : List Observation) :
    check l z pr fuel attempts mode packets obs ↔ test l z pr fuel attempts mode packets obs := by
  unfold check test
  cases (run (rawBefore pr fuel attempts br ks mode) (shared (tape obs))).run.1 with
  | none => simp
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp only [search_iff,Pair,Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun h _ _ ⟨rfl,_⟩ => h,fun h => h a b ⟨rfl,rfl⟩⟩

theorem finite :
    Certificate l z pr fuel attempts mode packets ↔
    ∀ obs ∈ logs (before pr fuel attempts br ks mode), check l z pr fuel attempts mode packets obs := by
  simp only [Certificate,check_iff]

end
end FormalProof4FHE.HasteBoots.WhirMuGate
