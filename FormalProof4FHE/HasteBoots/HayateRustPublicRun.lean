module
public import FormalProof4FHE.HasteBoots.HayateRustSoundness
public import FormalProof4FHE.HasteBoots.HayateRustReplay
public import FormalProof4FHE.HasteBoots.HayatePublicTrace

@[expose] public section
/-!
# Counting a public setup and a source verifier on one clock

A verifier that has returned may take local steps through a fixed
deadline. These steps preserve its state, the book and the call count.
The budget includes the eight parameter hashes and both public tables.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustPublicRun

open InputIndexedOracle (World Input)
open HayateStatementWords (Key)
open HayatePreprocess (prepare Setup cost)
open HayateCommands (Driver verifier)
open HayateRustReplay (Reached)
open HayateCommandRun (begin)
open HayateCallList (asked)
open HayateArchive (book)
open HayateRustBreach (Evidence failure)
open HayateProfileBytes (app)
open HayateFlow (Cursor)
open NativeRootMessage (Digest)
open HayateXofReader (Verifier)
open HayateLocations (Version)
open HayateClean (Work)
open HayateByteDomain (D X)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000

variable {m i j : ℕ} {S : Type} {p : Driver S}
    {w : World} {z : Digest × S} {xs : List Input} {c : Cursor} {t : S}

theorem count (v : Verifier m S) (s : S) (w : World) (j : ℕ) :
    (book v w s j).length = (asked v w s j).length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [HayateArchive.next,List.length_append,ih,asked,List.length_append]
    cases v.ask j (HayateXofReader.run v w s j) <;> rfl

def Idles (p : Driver S) (i j : ℕ) (c : Cursor) (t : S) :=
  i ≤ j ∧ ∀ k, i ≤ k → k < j → p k c t = .next t

theorem padded (h : Reached m p app w z i xs c t) (waits : Idles p i j c t) :
    Reached m p app w z j xs c t ∧
    book (verifier m p) w (begin app z) j = book (verifier m p) w (begin app z) i := by
  obtain ⟨le,quiet⟩ := waits
  induction j,le using Nat.le_induction with
  | base => exact ⟨h,rfl⟩
  | succ k hk ih =>
    obtain ⟨here,eq⟩ := ih (fun r a b => quiet r a (Nat.lt_succ_of_lt b))
    have localOp := quiet k hk (by omega)
    refine ⟨here.localStep localOp,?_⟩
    rw [HayateArchive.next,eq,here.ran]
    change _ ++ HayateArchive.save (HayateCommands.command m c (p k c t)).ask
      ((HayateCommands.command m c (p k c t)).ask.map _) = _
    rw [localOp]
    exact List.append_nil _

variable {B : Type} {ver : Version} {k e g h : ℕ}
    {domain : 34 ≤ m} {prof : Protocol16BlowupProfile} {pk : Key}
    {d : Setup → Driver S} {init : Work (D m) (X m) B → S}
    {x : Work (D m) (X m) B}

local notation "setup" => prepare prof pk w
local notation "head" => (HayatePublicStart.id prof w,init x)
local notation "start" => begin app head
local notation "proof" => verifier m (d setup)
local notation "all" => HayatePublicStart.run m prof pk d w (init x) j

theorem joins {calls : ℕ} (limit : 1830 ≤ m)
    (ready : Reached m (d setup) app w head i xs c t)
    (waits : Idles (d setup) i j c t)
    (budget : cost prof + xs.length ≤ calls)
    (bad : Evidence domain prof pk ver k e g h (book proof w start i) setup) :
    failure domain prof pk ver k e g h calls d j init w x := by
  obtain ⟨done,same⟩ := padded ready waits
  have pass : HayateReference.finish (fun _ => True) (all).1 := by
    apply (HayatePublicTrace.accepts m prof pk d w (init x) j limit (fun _ => True)).mpr
    rw [done.ran]
    trivial
  have part := HayatePublicTrace.split m prof pk d w (init x) j limit
  have length := HayatePublicTrace.count m prof pk d w (init x) limit
  refine ⟨⟨pass,?_⟩,setup,?_,?_⟩
  · rw [part,List.length_append,length,count,done.history]
    exact budget
  · rw [HayatePublicStart.equal m prof pk d w (init x) j limit] at pass ⊢
    exact HayatePreprocessed.snapshot prof pk d m w head j limit (fun _ => True) pass
  change Evidence _ _ _ _ _ _ _ _ ((all).2.drop (cost prof)) _
  rw [← length,part,List.drop_left,same]
  exact bad

/-- The inspection accepts either charged exception independently of its
    packet. For a nonempty batch there is always a failing claim to use in
    that branch of the reduction, even when no handoff was recovered. -/
theorem failing (pos : 0 < k) (base : HayateCircuit.Claim k) :
    ∃ c : HayateCircuit.Claim k, HayateSecurity.fails c := by
  by_contra none
  have faithful (c : HayateCircuit.Claim k) : c.faithful := by
    by_contra bad
    exact none ⟨c,.inr (.inr bad)⟩
  let i : Fin k := ⟨0,pos⟩
  obtain ⟨a,ha,ok,_⟩ := faithful { base with handoff := fun _ => 0 } i
  obtain ⟨b,hb,yes,_⟩ := faithful { base with handoff := fun _ => 1 } i
  have eq : a = b := Option.some.inj (ok.symm.trans yes)
  exact (zero_ne_one : (0 : HayateTransform.Pair) ≠ 1)
    (ha.symm.trans (eq ▸ hb : a.accumulator = (1 : HayateTransform.Pair)))

end
end FormalProof4FHE.HasteBoots.HayateRustPublicRun
