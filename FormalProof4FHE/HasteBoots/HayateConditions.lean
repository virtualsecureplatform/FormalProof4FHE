module
public import FormalProof4FHE.HasteBoots.HayatePathCheck

@[expose] public section
/-!
# Vector commitment conditions for rechecked authentication paths

The one-oracle extractor returns each message together with the
corresponding path. A missing path yields a missing message. If the
database contains a collision it returns an entirely empty record,
which opens successfully on its empty domain. On every collision-free
database it is binding even for the proof material.
-/
namespace FormalProof4FHE.HasteBoots.HayateConditions

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open HayateChain (Path read)
open HayateDatabase (Probe cache)
open HayatePathCheck (Format Proof opening)
open HayateOneOracle (bundle extractor)
open Quantum OracleSpec OracleComp
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

abbrev Cells (X M : Type) (l k : ℕ) := Fin l → Option (M × Path X k)
abbrev Record (X M : Type) (l k : ℕ) := PartialVec l M × Proof X l k

variable {X S M C : Type} {l k : ℕ} (enc : X ↪ Input) (a : Format X M S C l)

def probe (k : ℕ) (cm : C) : Probe (Cells X M l k) (l*k) :=
  (bundle (fun i => HayateChain.probe enc a.parse k (a.state cm i) (a.root cm i))).weaken
    (by rw [Fintype.card_fin])

def report (v : Option (Cells X M l k)) : Record X M l k :=
  ((fun i => (v.bind (fun w => w i)).map Prod.fst),
   (fun i => (v.bind (fun w => w i)).map Prod.snd))

variable (cm : C) (D : Database X Digest)

def recover (k : ℕ) := report ((probe enc a k cm).label enc D)

theorem selected (free : D.CollisionFree) (i : Fin l) (p : Path X k) (m : M)
    (ok : read enc a.parse (cache enc D) k (a.state cm i) (a.root cm i) = some (m,p)) :
    (recover enc a cm D k).1 i = some m ∧ (recover enc a cm D k).2 i = some p := by
  rw [recover,Probe.label,ite_eq_left free]
  change (Option.map Prod.fst (read _ _ _ _ _ _) = _) ∧
    (Option.map Prod.snd (read _ _ _ _ _ _) = _)
  rw [ok]
  exact ⟨rfl,rfl⟩

theorem binding (free : D.CollisionFree) (v : PartialVec l M) (pf : Proof X l k)
    (ok : a.accepted cm v pf enc D) :
    (recover enc a cm D k).1.Agrees v ∧ opening v.dom (recover enc a cm D k).2 = pf := by
  have h (i : Fin l) : (v i = none ∧ pf i = none) ∨
      ∃ m p, v i = some m ∧ pf i = some p ∧
        (recover enc a cm D k).1 i = some m ∧ (recover enc a cm D k).2 i = some p := by
    rcases ok i with missing|⟨m,p,hv,hp,shape,seen⟩
    · exact Or.inl missing
    have found := HayateChain.complete enc a.parse _ ((HayateDatabase.free enc D).mp free)
      shape seen p.limit
    exact Or.inr ⟨m,p,hv,hp,selected _ _ _ _ free i p m found⟩
  constructor
  · intro i m e
    rcases h i with ⟨noneAt,_⟩|⟨x,_,hv,_,read,_⟩
    · simp [e] at noneAt
    exact read.trans (hv.symm.trans e)
  funext i
  rcases h i with ⟨hv,hp⟩|⟨m,p,hv,hp,_,found⟩
  · simp [opening,hv,hp]
  simp [opening,hv,hp,found]

theorem valid (k : ℕ) :
    let z := recover enc a cm D k
    a.accepted cm z.1 (opening z.1.dom z.2) enc D := by
  intro z i
  by_cases free : D.CollisionFree
  · cases h : read enc a.parse (cache enc D) k (a.state cm i) (a.root cm i) with
    | none =>
      have hv : z.1 i = none := by
        unfold z recover Probe.label
        rw [ite_eq_left free]
        change Option.map Prod.fst (read _ _ _ _ _ _) = none
        rw [h]
        rfl
      exact Or.inl ⟨hv,by simp [opening,hv]⟩
    | some value =>
      obtain ⟨m,p⟩ := value
      have ⟨hv,hp⟩ : z.1 i = some m ∧ z.2 i = some p := selected _ _ _ _ free i p m h
      have pass := HayateChain.sound _ _ _ h
      exact Or.inr ⟨m,p,hv,by simp [z,opening,hv,hp],pass⟩
  have hv : z.1 i = none := by
    unfold z recover Probe.label
    rw [ite_eq_right free]
    rfl
  exact Or.inl ⟨hv,by simp [opening,hv]⟩

abbrev cells (X : Type) (l k : ℕ) := fun _ : Fin 1 => Proof X l k
abbrev len (l : ℕ) := fun _ : Fin 1 => l

def extraction (k : ℕ) :
    MultiExtractor 1 C (DmOf (len l) M (cells X l k)) (Fin 1 → Database X Digest) :=
  extractor enc (probe enc a k) report

theorem literal (k : ℕ) :
    (extraction enc a k).AdmissibleLiteral (fun _ => (fun _ => none, fun _ => none)) :=
  HayateOneOracle.literal enc (probe enc a k) report

variable (commit : Format.Commit X M C l k)

def scheme (_ : Fin 1) := (a.scheme commit).toVectorCommitment
def checker (i : Fin 1) : (scheme a commit i).NonadaptiveCheck := a.checker commit

theorem opens (i : Fin 1) (Q : Finset (Fin l)) (td pf : Proof X l k)
    (h : pf ∈ support ((scheme a commit i).opening Q td)) : pf = opening Q td := by
  change pf ∈ support (pure (opening Q td) : ProbComp _) at h
  simpa using h

theorem conditions :
    Conditions (ℓ := len l) (Td := cells X l k) (Pf := cells X l k)
      (scheme a commit) (checker a commit) (extraction enc a k) (fun _ _ => none)
      {D | D.CollisionFree} := by
  refine ⟨(literal enc a k).admissible,Database.collisionFree_empty,?_,?_⟩
  · intro hk idx _ cm v pf Ds free ok i
    have hi : idx i = 0 := Subsingleton.elim _ _
    have h := (a.exact_check (cm i) (v i) (pf i) commit enc _).mp (ok i)
    rw [hi] at h
    obtain ⟨agree,eq⟩ := binding _ _ _ _ (free 0) _ _ h
    exact ⟨agree,fun p hp => (opens a commit i _ _ p hp).trans eq⟩
  intro hk idx _ cm Ds i pf hp
  have hi : idx i = 0 := Subsingleton.elim _ _
  rw [opens a commit i _ _ pf hp,hi]
  exact (a.exact_check _ _ _ commit enc _).mpr (valid enc a (cm i) (Ds 0) k)

theorem q1_le (qs : ℕ) : q1 (ℓ := len l) (Td := cells X l k) (Pf := cells X l k)
    (VC := scheme a commit) (checker a commit) qs ≤ qs*k := by
  unfold q1
  apply Finset.sup_le
  intro v hv
  change ∑ i, (v i).val*k ≤ qs*k
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right k (Finset.mem_filter.mp hv).2

theorem q2_le : q2 (ℓ := len l) (Td := cells X l k) (Pf := cells X l k)
    (VC := scheme a commit) (checker a commit) ≤ l*k :=
  Finset.sup_le (fun _ _ => le_rfl)

end
end FormalProof4FHE.HasteBoots.HayateConditions
