module
public import FormalProof4FHE.HasteBoots.HayateRustMenu
public import FormalProof4FHE.HasteBoots.HayateQueryPq128

@[expose] public section
/-!
# Preserving the branch through call tracking and time compression
-/
namespace FormalProof4FHE.HasteBoots.HayateRustFixedCalls

open InputIndexedOracle (World)
open HayateByteDomain (D X)
open HayateByteCalls (tapes)
open HayateXofReader (Verifier run old short combine)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateNamed (Schema)
open HayateRoleHistory (Names)
open HayateObserved (Packet)
open HayateTranscriptCheck (Collection uniform accepted)
open HayateLong (Circuit)
open HayateClean (Work)
open HayateFull (Integrity)
open HayateRustSelector (Detector)
open HayateRustScreen (Branch)
open HayateTranscriptCheck (rotation switching check)
open HayateFullSecurity (Refines fixed)
open HayateHalting (Fits)
open HayateSecurity (fails)
open HayateJournal (tape)
open HayateDatabase (cache)
open HayateRecheck (table)
open HayateByteDomain (right)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateRustRecognized (Known Ready)
open HayateRustMenu (Supported)
open HayateRustEnvelope (Event)
open HayateQueryRun (machine start position)
open HayateQueryEvents (decision Within)
open HayateCalls (track names)
open HayateConformance (Conforms)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {J : Type} {m : ℕ} (tag : Detector (D m) J) (idx : J)

variable {k r : ℕ} {S G P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Seen v} {u' : Seen w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (rot : Schema cert u (HayateStagePrefix.main prof r))
    (sw : Schema cert' u' (HayateStagePrefix.key prof small))
    (a : Names m S (bill v)) (b : Names m S (bill w))
    (c : Collection m S G P P' prof r k)

    (out : Packet S P P' prof r k)
    {B : Type}
    (verifier : Verifier m S) (steps : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : S → Prop)


theorem compressed [Fintype B] [DecidableEq B]
    (ok : Refines size small rot sw a b c out verifier steps init verify)
    (labels : Known tag idx a b out verifier steps init verify)
    (mainFits : Fits (bill v)) (keyFits : Fits (bill w))
    (calls : ℕ) (cap : Within verifier steps calls init verify) (limit : calls ≤ 2^40) :
    Supported tag idx (machine verifier steps) calls (start verifier steps ∘ init)
      (HayateFull.loss verifier steps init verify (fun s => (out s).1) fails) := by
  have h := HayateQueryRefinement.lifted size small rot sw a b c out verifier steps
    init verify calls cap ok
  have marked : Known tag idx (a ∘ Prod.snd) (b ∘ Prod.snd) (out ∘ Prod.snd)
      (machine verifier steps) calls (start verifier steps ∘ init) (decision steps verify) := by
    intro world z
    dsimp only [Function.comp_apply]
    intro pass
    obtain ⟨bound,eq,accept⟩ := HayateQueryEvents.done verifier steps calls verify
      (w := world) (s := init z) pass
    unfold position at eq
    rw [eq,HayateQueryLog.agree _ _ _ _ calls bound]
    exact labels world z accept
  refine ⟨_,?_,?_,HayateRustRecognized.ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ limit h marked
    mainFits keyFits⟩
  · rintro w x ⟨pass,err⟩
    obtain ⟨done,eq⟩ := HayateQueryEvents.yes verifier steps calls init verify cap w x pass
    refine ⟨done,?_⟩
    change fails (out (position verifier steps w (init x) calls).2).1
    rw [eq]
    exact err
  intro world z
  dsimp only [Function.comp_apply]
  rintro ⟨pass,bad⟩
  obtain ⟨n,same⟩ := h.1 world z pass
  refine ⟨n,fun y close => ?_⟩
  obtain ⟨yes,eq⟩ := same y close
  exact ⟨⟨yes,(congrArg fails eq).mpr bad⟩,rfl⟩

def Labels (db : Cache) (ds : List (D m)) (n : ℕ) :=
  n ≤ ds.length ∧ ∀ x ∈ ds, (tag x).read db = some idx

theorem Labels.name {db : Cache} {ds : List (D m)} {n : ℕ}
    (ok : Labels tag idx db ds n) (domain : 34 ≤ m) (x : S)
    (o : ℕ) (xs : List Bool) (le : o+xs.length ≤ n) (i : Fin xs.length) :
    (tag (names domain o xs (x,ds) i)).read db = some idx := by
  have lt : o + i.val < ds.length := (Nat.add_lt_add_left i.isLt _).trans_le (le.trans ok.1)
  unfold names
  rw [List.getElem?_eq_getElem lt]
  exact ok.2 _ (List.getElem_mem lt)

abbrev Source (verifier : Verifier m S) (steps : ℕ) (init : Work (D m) (HayateByteDomain.X m) B → S)
    (calls : ℕ) (e : Event m B) :=
  Supported tag idx (machine (track verifier) steps) calls
    (start (track verifier) steps ∘ (fun z => (init z,[]))) e

theorem supported [Fintype B] [DecidableEq B] (domain : 34 ≤ m)
    (ok : Conforms size small rot sw domain out verifier steps init verify)
    (marked : ∀ world z, let h := run verifier world (init z) steps
      verify h → (out h).2 ≠ none →
      Labels tag idx (old verifier world (init z) steps) (HayateCalls.tape verifier world
        (init z) steps) ((bill v).length + (bill w).length))
    (mainFits : Fits (bill v)) (keyFits : Fits (bill w))
    (calls : ℕ) (cap : Within verifier steps calls init verify) (limit : calls ≤ 2^40) :
    Source tag idx verifier steps init calls
      (HayateFull.loss verifier steps init verify (fun s => (out s).1) fails) := by
  have h := HayateConformance.refines size small rot sw domain out verifier steps init verify ok
  have labels : Known tag idx (names domain 0 (bill v)) (names domain (bill v).length (bill w))
      (fun z => out z.1) (track verifier) steps (fun z => (init z,[])) (fun z => verify z.1) := by
    intro world z
    rw [HayateCalls.actual,HayateCalls.unchanged]
    dsimp only
    intro pass present
    have all := marked world z pass present
    exact ⟨all.name _ _ domain _ _ _ (by omega),all.name _ _ domain _ _ _ le_rfl⟩
  have sub := compressed tag idx size small rot sw _ _ _ _ _ _ _ _ h labels mainFits keyFits
    calls (HayateQueryPq128.tracked verifier steps init verify cap) limit
  refine sub.mono ?_
  intro world z
  unfold HayateFull.loss
  rw [HayateCalls.actual]
  exact fun h => h
end
end FormalProof4FHE.HasteBoots.HayateRustFixedCalls
