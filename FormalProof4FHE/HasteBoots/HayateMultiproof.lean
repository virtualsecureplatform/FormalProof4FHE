module
public import FormalProof4FHE.HasteBoots.HayateFetch
public import FormalProof4FHE.HasteBoots.HayateRepresentable

@[expose] public section
/-!
# WHIR verification with multiproofs

Every submitted word must be the one defined by its commitment
cache. Verification operates on supplied blocks and the shared
final cache. The received-word verifier is equivalent to this
check, given authentication at the sampled positions and no loss
at any of the trees. The original verifier's list construction
and exceptional events need no access to the later replies.
-/
namespace FormalProof4FHE.HasteBoots.HayateMultiproof

open HayateWhirScript (Proof round fold bill finalBill)
open HayateSumcheck (Claim)
open HayateSumcheckScript (endpoints)
open HayateGoldSix (K)
open HayateWhir (Frame)
open HayateCandidates (Row)
open HayateBlocks (Access)
open HayateProfiles (Tape)
open HayateFetch (indices advance)
open HayateRepresentable (serial mapped)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

inductive Opening : {n : ℕ} → {bs : List Bool} → Proof n bs → Type
  | last {b k d t : ℕ} (f : Frame b k d t) (target : Row) (a : Access b k)
      (word : a.frozen = f.word) : Opening (.last f target)
  | next {b k d t : ℕ} {bs : List Bool} (f : Frame b k d t) (y : K) {q : Proof d bs}
      (a : Access b k) (word : a.frozen = f.word) (rest : Opening q) : Opening (.next f y q)

namespace Opening

variable {n : ℕ} {bs : List Bool} {p : Proof n bs} (final : Cache)

def loss : {n : ℕ} → {bs : List Bool} → {p : Proof n bs} → Opening p → Prop
  | _,_,_,.last _ _ a _ => a.loss final
  | _,_,_,.next _ _ a _ rest => a.loss final ∨ loss rest

/-- All paths are checked at distinct indices. -/
def paths : {n : ℕ} → {bs : List Bool} → {p : Proof n bs} →
    Opening p → Claim → List Tape → Prop
  | _,_,_,@Opening.last _ k _ _ f _ a _,c,l =>
    let raw := (fold f c).run l
    a.check final (indices (round f raw ((l.drop k).headD 0)))
  | _,_,_,@Opening.next _ k _ _ _ f y _ a _ rest,c,l =>
    let raw := (fold f c).run l
    let z := (l.drop k).headD 0
    let q := (l.drop k).tail.headD 0
    let g := (l.drop k).tail.tail.headD 0
    let r := round f raw q
    a.check final (indices r) ∧ paths rest (r.advance c z y g) (l.drop k).tail.tail.tail

/-- The equations use values read at the indices of the multiproof. -/
def verify : {n : ℕ} → {bs : List Bool} → {p : Proof n bs} →
    Opening p → Claim → List Tape → Prop
  | _,_,_,@Opening.last _ k d _ f target a _,c,l =>
    let raw := (fold f c).run l
    let r := round f raw ((l.drop k).headD 0)
    a.check final (indices r) ∧ endpoints k c f.msg raw ∧
      HayateFetch.compare r a target ∧ (r.state c).correct d target
  | _,_,_,@Opening.next _ k _ _ _ f y _ a _ rest,c,l =>
    let raw := (fold f c).run l
    let z := (l.drop k).headD 0
    let q := (l.drop k).tail.headD 0
    let g := (l.drop k).tail.tail.headD 0
    let r := round f raw q
    a.check final (indices r) ∧ endpoints k c f.msg raw ∧
      verify rest (advance r a c z y g) (l.drop k).tail.tail.tail

theorem equivalence (u : Opening p) (c : Claim) (l : List Tape) (stable : ¬ u.loss final) :
    u.verify final c l ↔ u.paths final c l ∧ (p.program c).run l := by
  induction u generalizing c l with
  | @last b k d t f target a word =>
    rw [verify,paths,Proof.program]
    unfold finalBill
    rw [serial,mapped,List.length_replicate]
    apply and_congr_right
    intro checked
    rw [HayateFetch.comparison _ _ final word checked stable]
    rfl
  | @next b k d t bs f y q a word rest ih =>
    rw [loss] at stable
    obtain ⟨here,later⟩ := not_or.mp stable
    rw [verify,paths,Proof.program]
    unfold bill
    rw [serial,List.length_replicate]
    dsimp only
    rw [and_assoc]
    apply and_congr_right
    intro checked
    rw [HayateFetch.next _ _ final word checked here,ih _ _ later,and_left_comm]
    apply and_congr_right
    intro _
    let raw := (fold f c).run l
    let z := (l.drop k).headD 0
    let query := (l.drop k).tail.headD 0
    let g := (l.drop k).tail.tail.headD 0
    let c' := (round f raw query).advance c z y g
    exact iff_of_eq (mapped (q.program c') (fun pass => endpoints k c f.msg raw ∧ pass)
      (l.drop k).tail.tail.tail).symm

end Opening
end
end FormalProof4FHE.HasteBoots.HayateMultiproof
