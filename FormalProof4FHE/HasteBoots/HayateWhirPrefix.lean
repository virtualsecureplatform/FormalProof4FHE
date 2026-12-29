module
public import FormalProof4FHE.HasteBoots.HayateGuide
public import FormalProof4FHE.HasteBoots.HayateWhirScript

@[expose] public section
/-!
# What each WHIR request needs from the prover

While the fold is running, retain exactly the sumcheck messages
through the current one. The next received word determines the list
used at the OOD point. Its reply comes into scope only at the query
request. The shift uses that reply and the earlier query tape.
The terminal vector is needed only at the final query.
-/
namespace FormalProof4FHE.HasteBoots.HayateWhirPrefix

open HayateGuide (Guide mapped earlier later)
open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateScript (Script)
open HayateChecks (Test)
open HayateCandidates (Book)
open HayateSumcheck (Claim Bytes Messages)
open HayateWhir (Frame Round)
open HayateWhirScript (Proof round fold ood query shift)
open WhirAgreement (Line Cube)
open HayateCandidates (Row)
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {n j E b k d t : ℕ} {I : Type} {bs : List Bool}

open HayateSumcheckScript in
theorem sumcheck (C : I → Submodule K (Fin n → K)) (s : Book j)
    (line : Line C E) (size : E ≤ 2^74) (d k : ℕ)
    (eval : K[X] → Row) (v : Cube k → Fin n → K) (c : Claim)
    (u w : Messages k) (xs : List Tape)
    (agree : ∀ i : Fin k, i.val ≤ xs.length → u i = w i) :
    (program C s line size d k eval v c u).current xs =
    (program C s line size d k eval v c w).current xs := by
  induction k generalizing eval c xs with
  | zero => rfl
  | succ k ih =>
    have e := agree 0 (Nat.zero_le _)
    cases xs with
    | nil => simp only [program,List.replicate_succ,Script.current,e]
    | cons y ys =>
      simp only [program,List.replicate_succ,Script.current,mapped,e]
      exact ih _ _ _ _ _ ys (fun i hi => agree i.succ (Nat.succ_le_succ hi))

def trim (f : Frame b k d t) (l : ℕ) : Frame b k d t :=
  {f with msg := fun i => if i.val ≤ l then f.msg i else 0}

theorem fold_now (f : Frame b k d t) (c : Claim) (xs : List Tape) :
    (fold (trim f xs.length) c).current xs = (fold f c).current xs := by
  unfold fold
  apply sumcheck
  intro i h
  simp only [trim,ite_eq_left h]

inductive Entry where
  | sum {b k d t : ℕ} (f : Frame b k d t) (c : Claim) (xs : List Tape)
  | point {d : ℕ} (s : Book d) (small : d ≤ 18)
  | coset {b k d t : ℕ} (r : Round b k d t) (s : Book d) (z : Tape) (y : K)
  | combine {b k d t : ℕ} (r : Round b k d t) (c : Claim) (s : Book d) (z : Tape) (y : K)
  | final {b k d t : ℕ} (r : Round b k d t) (target : Row)
  | done

def Entry.test : Entry → Test
  | .sum f c xs => (fold f c).current xs
  | .point s small => (ood s small).current []
  | .coset r s z y => (query r s z y).current []
  | .combine r c s z y => (shift r c s z y).current []
  | .final r target => r.queryTest target
  | .done => .skip

def visible {n : ℕ} {bs : List Bool} (p : Proof n bs) (c : Claim) (xs : List Tape) : Entry :=
  match p with
  | @Proof.last _ k _ _ f target =>
    if xs.length < k then .sum (trim f xs.length) c xs else
      match xs.drop k with
      | [] => .final (round f ((fold f c).run xs) 0) target
      | _ :: _ => .done
  | @Proof.next _ k _ _ _ f y rest =>
    if xs.length < k then .sum (trim f xs.length) c xs else
      let raw := (fold f c).run xs
      match xs.drop k with
      | [] => .point rest.book f.small
      | [z] => .coset (round f raw 0) rest.book z y
      | [z,q] => .combine (round f raw q) c rest.book z y
      | z :: q :: g :: tail => visible rest ((round f raw q).advance c z y g) tail

theorem read (p : Proof n bs) (c : Claim) (xs : List Tape) :
    (visible p c xs).test = ((p.program c).current xs) := by
  induction p generalizing c xs with
  | @last b k d t f target =>
    simp only [visible,Proof.program,HayateWhirScript.finalBill]
    by_cases h : xs.length < k
    · rw [ite_eq_left h,earlier (fold f c) _ xs (by simpa using h),Entry.test,fold_now]
    rw [ite_eq_right h,later (fold f c) _ xs (by simpa using le_of_not_gt h),mapped,List.length_replicate]
    cases xs.drop k <;> rfl
  | @next b k d t bs f y rest ih =>
    simp only [visible,Proof.program,HayateWhirScript.bill]
    by_cases h : xs.length < k
    · rw [ite_eq_left h,earlier (fold f c) _ xs (by simpa using h),Entry.test,fold_now]
    rw [ite_eq_right h,later (fold f c) _ xs (by simpa using le_of_not_gt h),List.length_replicate]
    cases xs.drop k with
    | nil => rfl
    | cons z zs =>
      cases zs with
      | nil => rfl
      | cons q qs =>
        cases qs with
        | nil => rfl
        | cons g gs =>
          change (visible rest _ gs).test = ((rest.program _).map _).current gs
          rw [mapped,ih]

def guide : Guide (fun z : Proof n bs × Claim => z.1.program z.2) where
  Data := Entry
  view z := visible z.1 z.2
  determined := by
    intro a b xs _ eq
    rw [← read,← read,eq]

end
end FormalProof4FHE.HasteBoots.HayateWhirPrefix
