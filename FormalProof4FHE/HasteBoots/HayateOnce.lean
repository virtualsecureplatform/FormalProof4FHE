module
public import FormalProof4FHE.HasteBoots.HayateNamed
public import FormalProof4FHE.HasteBoots.HayateIntegrity

@[expose] public section
/-!
# One submitted proof and one partial log for both roles

A completed path verifies the two packets against its named log
once. A stopped sampler needs neither a packet nor a log. Invalid
encodings may return no proof. The probability bound covers all
stops, logged collisions and successful false claims.
-/
namespace FormalProof4FHE.HasteBoots.HayateOnce

open InputIndexedOracle (Input)
open HayateProfiles (Tape)
open HayateSide (Visible)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateNamed (Schema checks admitted)
open HayateRequests (Reader)
open HayateDatabase (cache)
open HayateConsistency (Log seen agrees)
open HayateRecheck (table extends_log)
open HayateExecution (bill)
open HayateHalting (Fits)
open HayateSecurity (fails)
open HayateLogTransfer (Transcript chance)
open HayateTwoOracles (Program)
open HayateQueryCosts (combined)
open HayateIntegrity (Sound)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22500

structure Proof (P P' : Type) (prof : Protocol16BlowupProfile) (r k : ℕ) where
  main : Main prof r
  key : Key prof k
  rotation : P
  switching : P'

structure Receipt (χ P P' : Type) [DecidableEq χ] (prof : Protocol16BlowupProfile) (r k : ℕ) where
  claim : Claim k
  log : Log χ
  cap : (loggedCells log).card ≤ 2^65
  proof : Option (Proof P P' prof r k)

abbrev Output (D V χ P P' : Type) [DecidableEq χ] (prof : Protocol16BlowupProfile) (r k : ℕ) :=
  (D → Tape) → V → Receipt χ P P' prof r k

variable {D χ V B P X Y P' X' Y' : Type} [DecidableEq D] [DecidableEq χ]
    {r g j n k g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {left : Certificate main} {right : Certificate key}
    {m : Seen v} {s : Seen w} {prof : Protocol16BlowupProfile}
    (enc : χ ↪ Input) (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (rot : Schema left m (HayateStagePrefix.main prof r))
    (sw : Schema right s (HayateStagePrefix.key prof small))
    (a : Reader D V m) (b : Reader D V s) (f : D → Tape) (z : V)
    (o : Receipt χ P P' prof r k)

def halted := a.stopped f z ∨ b.stopped f z

def conflict := WhirMultiProof.Collision (cache enc (table o.log))

theorem clear {d : HayateSide.Memory χ} (free : d.CollisionFree) (reads : seen o.log d) :
    ¬ conflict enc o := by
  have le := extends_log enc o.log reads
  rintro ⟨x,y,t,ne,hx,hy⟩
  exact (HayateDatabase.free enc d).mp free ⟨x,y,t,ne,le x t hx,le y t hy⟩

def passed := ∃ t, o.proof = some t ∧
  let old := cache enc (table o.log)
  checks rot (HayateParcel.main t.main t.key size small) t.rotation a f z old o.claim ∧
  checks sw (HayateParcel.key t.main t.key size small) t.switching b f z old o.claim

theorem registered (h : passed enc size small rot sw a b f z o) :
    ∃ rec : HayateLogged.Record χ prof r k, rec.log = o.log ∧ rec.claim = o.claim ∧
      HayateLogGame.registered enc small left right a b f z rec := by
  obtain ⟨t,_,hm,hk⟩ := h
  refine ⟨⟨o.claim,t.main,t.key,o.log,o.cap⟩,rfl,rfl,?_⟩
  intro d reads free
  have good := (HayateDatabase.free enc d).mp free
  have le := extends_log enc o.log reads
  have one := admitted rot (HayateParcel.main t.main t.key size small) t.rotation a f z
    (cache enc (table o.log)) o.claim le good hm
  have two := admitted sw (HayateParcel.key t.main t.key size small) t.switching b f z
    (cache enc (table o.log)) o.claim le good hk
  exact ⟨one,two⟩

section receipts
variable (u : Reader D V m) (y : Reader D V s) (out : Output D V χ P P' prof r k)

def transcript : Transcript D Tape χ V where
  log g i := if halted u y g i then [] else (out g i).log
  check g i := halted u y g i ∨ conflict enc (out g i) ∨
    passed enc size small rot sw u y g i (out g i) ∧ fails (out g i).claim
  cap g i := by
    split
    · simp [loggedCells]
    exact (out g i).cap

def verifier : HayateIntegrity.Decision D χ V k where
  claim g i := (out g i).claim
  accept g h i := halted u y g i ∨
    (conflict enc (out g i) ∨ passed enc size small rot sw u y g i (out g i)) ∧ agrees (out g i).log h

end receipts

variable (u : Reader D (Visible χ B) m) (y : Reader D (Visible χ B) s)
    (out : Output D (Visible χ B) χ P P' prof r k)

theorem covers :
    HayateExceptions.covered enc u.tests y.tests (transcript enc size small rot sw u y out) := by
  rintro f z ⟨pass,reads⟩ free
  by_contra! clean
  have no : ¬ halted u y f z.1 :=
    not_or.mpr ⟨Reader.uninterrupted _ _ _ _ free clean.1,Reader.uninterrupted _ _ _ _ free clean.2⟩
  change seen (if halted u y f z.1 then [] else (out f z.1).log) z.2 at reads
  rw [ite_eq_right no] at reads
  obtain ⟨ok,bad⟩ := (pass.resolve_left no).resolve_left (clear enc (out f z.1) free reads)
  obtain ⟨rec,logeq,claim,reg⟩ := registered enc size small rot sw u y f z.1 _ ok
  rw [← logeq] at reads
  let proj : HayateLogGame.Output D (Visible χ B) χ prof r k := fun _ _ => rec
  have h := HayateLogGame.covers enc small left right u y proj f z
  exact clean.1 ((h ⟨⟨.inr (.inr reg),claim.symm ▸ bad⟩,reads⟩ free).resolve_right clean.2)

variable [Fintype D] [Fintype χ] [Fintype B] [DecidableEq B] (p : Program D Tape χ B)
    {q : ℕ} (hr : Fits (bill v)) (hs : Fits (bill w)) (hq : q ≤ 2 * (2^64+2^40))
include hr hs hq

theorem all :
    chance p q (transcript enc size small rot sw u y out).actual ≤ combined q :=
  HayateExceptions.both p enc _ _ _ hq hr hs (covers enc size small rot sw u y out)

theorem sound : Sound (verifier enc size small rot sw u y out) p q := by
  apply HayateIntegrity.sound _ _ _ hq
  refine (HayateLogTransfer.mono p q ?_).trans
    (all enc size small rot sw u y out p hr hs hq)
  rintro f h i ⟨pass,bad⟩
  by_cases stop : halted u y f i
  · refine ⟨Or.inl stop,?_⟩
    change agrees (if halted u y f i then [] else (out f i).log) h
    simp [stop,HayateConsistency.actual]
  obtain ⟨ok,auth⟩ := pass.resolve_left stop
  refine ⟨Or.inr (ok.imp_right fun accepted => ⟨accepted,bad⟩),?_⟩
  change agrees (if halted u y f i then [] else (out f i).log) h
  rwa [ite_eq_right stop]

end
end FormalProof4FHE.HasteBoots.HayateOnce
