module
public import FormalProof4FHE.HasteBoots.HayatePublicTrace

@[expose] public section
/-!
# Removing the setup prefix from the verifier record

The setup book contains only digest requests. Its removal preserves
the challenge sequence and every challenge reply. The proof cache
is a restriction of the full cache even for repeated digest inputs.
-/
namespace FormalProof4FHE.HasteBoots.HayateProofBook

open InputIndexedOracle (Input World)
open HayateWire (contents)
open HayateArchive (Book book page lookup cache calls table ids tapes)
open HayateByteDomain (D left marked)
open HayateDomains (challenge)
open HayateCalls (record)
open HayateXofReader (Verifier)
open HayatePreprocess (cost Setup)
open HayatePublicStart (start verifier run)
open HayateStatementWords (Key)
open HayateCommands (Driver)
open WhirCacheAgreement (Extends)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 20000

variable {m : ℕ} {S : Type} {xs ys full : Book m}

structure Part (xs full : Book m) : Prop where
  names : calls xs = calls full
  answers : table xs = table full
  hashes : Extends (cache xs) (cache full)

theorem identifiers (h : Part xs full) (domain : 34 ≤ m) (off : ℕ) (l : List Bool) :
    ids xs domain off l = ids full domain off l := by
  funext i
  rw [ids,ids,h.names]

theorem draws (h : Part xs full) (domain : 34 ≤ m) (off : ℕ) (l : List Bool) :
    tapes xs domain off l = tapes full domain off l := by
  rw [tapes,tapes,identifiers h,h.answers]

theorem hashes (v : Verifier m S) (w : World) (s : S) (j : ℕ)
    (sub : xs ⊆ book v w s j) : Extends (cache xs) (cache (book v w s j)) := by
  intro x d h
  rw [cache] at h ⊢
  split at h <;> rename_i e
  · contradiction
  rw [ite_eq_right e]
  obtain ⟨t,seen,rfl⟩ := Option.map_eq_some_iff.mp h
  unfold lookup at seen
  obtain ⟨⟨a,b⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp seen
  have found := List.find?_some hit
  have hx : contents a = x := of_decide_eq_true found
  obtain ⟨rfl,i,lt,ask⟩ := (HayateArchive.entry v w s j a b).mp
    (sub (List.mem_of_find?_eq_some hit))
  rw [← hx,HayateArchive.found v w s j lt ask]
  rfl

def Quiet (b : Book m) := ∀ e ∈ b, ¬ marked e.1

theorem silent (h : Quiet xs) : calls xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [calls,List.flatMap_cons,record,dite_eq_right a]
    exact ih b

theorem challenge_table (h : Quiet xs) : table ys = table (xs ++ ys) := by
  funext d
  have miss : xs.find? (fun e => decide (contents e.1 = left m d)) = none := by
    rw [List.find?_eq_none]
    intro e he hit
    have eq : contents e.1 = left m d := of_decide_eq_true hit
    apply h e he
    rw [marked,eq]
    exact d.property
  rw [table,table,lookup,lookup,List.find?_append,miss]
  rfl

theorem keep (v : Verifier m S) (w : World) (s : S) (j : ℕ)
    (eq : book v w s j = xs ++ ys) (silentPrefix : Quiet xs) :
    Part ys (book v w s j) := by
  refine ⟨?_,?_,hashes v w s j (by rw [eq]; exact List.subset_append_right ..)⟩
  · have quiet := silent silentPrefix
    rw [eq,calls,calls,List.flatMap_append]
    unfold calls at quiet
    rw [quiet,List.nil_append]
  rw [eq]
  exact challenge_table silentPrefix

variable (p : Protocol16BlowupProfile) (pk : Key) (d : Setup → Driver S)
    (w : World) (s : S) (limit : 1830 ≤ m)

include limit
theorem setup : Quiet (book (verifier m p d) w (start p pk s) (cost p)) := by
  intro e he
  have seen := List.mem_map_of_mem (f := HayateSetupTrace.entry) he
  rw [HayatePublicTrace.exact m p pk d w s limit] at seen
  exact (HayatePreprocess.fits p pk w limit _ seen).2

theorem suffix (steps : ℕ) :
    let r := (run m p pk d w s steps).2
    Part (r.drop (cost p)) r := by
  have eq := HayatePublicTrace.split m p pk d w s steps limit
  have split := keep _ _ _ _ eq (setup p pk d w s limit)
  have len := HayatePublicTrace.count m p pk d w s limit
  dsimp only
  rw [show ((run m p pk d w s steps).2).drop (cost p) =
    (HayateArchive.book (HayateCommands.verifier m (d (HayatePreprocess.prepare p pk w)))
      w (HayateCommandRun.begin HayateProfileBytes.app (HayatePublicStart.id p w,s)) steps) by
    rw [eq]
    conv => lhs; arg 1; rw [← len]
    rw [List.drop_left]]
  exact split

end
end FormalProof4FHE.HasteBoots.HayateProofBook
