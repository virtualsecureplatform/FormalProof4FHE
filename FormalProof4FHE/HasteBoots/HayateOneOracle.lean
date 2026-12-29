module
public import FormalProof4FHE.HasteBoots.HayateDatabase
public import VCVio.Quantum.VC.Proof.OnlineSecurity
public import VCVio.Quantum.VC.Proof.Commutativity

@[expose] public section
/-!
# Reading packages of commitments on a single quantum oracle

One extraction query names a package of public roots. Different
queries can name different packages, with any pattern of shared
roots. The oracle family has one member. Its nonempty index tuples
have exactly one position, so the literal prefix condition and the
distinct-index condition agree. We bound the joint instability even
for an adaptively occupied set of recording keys.
-/
namespace FormalProof4FHE.HasteBoots.HayateOneOracle

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open WhirMultiProof (Cache)
open HayateDatabase (Probe)
open Quantum OracleSpec Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {X A C I : Type} {n : ℕ} (enc : X ↪ Input)

def bundle [Fintype I] (p : I → Probe A n) : Probe (I → A) (Fintype.card I * n) where
  read old i := (p i).read old
  watch old := univ.biUnion (fun i => (p i).watch old)
  bound old := by
    refine card_biUnion_le.trans ((sum_le_sum (fun i _ => (p i).bound old)).trans ?_)
    rw [sum_const,card_univ,smul_eq_mul]
  stable old final le free safe := by
    funext i
    refine (p i).stable _ _ le free ?_
    rintro ⟨k,d,h,hf,ho⟩
    exact safe ⟨k,d,mem_biUnion.mpr ⟨i,mem_univ _,h⟩,hf,ho⟩

theorem project [Fintype I] (p : I → Probe A n) (D : Database X Digest) (i : I) :
    ((bundle p).label enc D).map (fun f => f i) = (p i).label enc D := by
  simp only [Probe.label]
  split <;> rfl

abbrev Output (A : Type) (_ : Fin 1) := A

variable {B : Type} (p : C → Probe A n) (response : Option A → B)

def extractor : MultiExtractor 1 C (Output B) (Fin 1 → Database X Digest) where
  extract tic D i := response ((p (tic.cm i)).label enc (D 0))

theorem unique (t : TpIC 1 C) (i j : Fin t.1.len) : i = j := by
  have h := t.1.len_le
  exact Fin.ext (by omega)

theorem literal : (extractor enc p response).AdmissibleLiteral (fun _ => response none) := by
  constructor
  · intro tic _ no
    exact (no (fun i j _ => unique tic i j)).elim
  intro tic _ j h i
  rfl

theorem admissible : (extractor enc p response).Admissible (fun _ => response none) := (literal enc p response).admissible

def head (t : TpIC 1 C) := t.cm ⟨0,t.1.len_pos⟩

theorem atKey (t : TpIC 1 C) (Dfix : Fin 1 → Database X Digest) (i : Fin 1)
    (D : Database X Digest) (j : Fin t.1.len) :
    (extractor enc p response).extract t (Function.update Dfix i D) j =
      response ((p (head t)).label enc D) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp only [extractor,Function.update_self,head,unique t j ⟨0,t.1.len_pos⟩]

variable [Fintype X] [DecidableEq X] [UniformAnswerMeasure (X →ₒ Digest)]

theorem single (t : TpIC 1 C) (Dfix : Fin 1 → Database X Digest) (i : Fin 1) (s : ℕ) :
    Database.instability (onlineLabel (extractor enc p response) ![t] Dfix i) s ≤
      ((s+n : ℕ) : ℝ≥0∞) / 2^512 := by
  refine (Database.instability_le_of_eq_imp _ ((p (head t)).label enc) ?_ s).trans
    ((p (head t)).instability enc s)
  intro D D' eq
  funext a j
  fin_cases a
  simp only [onlineLabel_apply,atKey]
  exact congrArg response eq

theorem joint (keys : Finset (TpIC 1 C)) (Dfix : Fin 1 → Database X Digest) (i : Fin 1)
    (s : ℕ) :
    Database.instability (fun D => fun q : keys =>
        (extractor enc p response).extract q.val (Function.update Dfix i D)) s ≤
      ((s+keys.card*n : ℕ) : ℝ≥0∞) / 2^512 := by
  let probes := fun q : keys => p (head q.val)
  refine (Database.instability_le_of_eq_imp _ ((bundle probes).label enc) ?_ s).trans ?_
  · intro D D' eq
    funext q j
    rw [atKey,atKey]
    apply congrArg response
    exact (project enc probes D q).symm.trans
      ((congrArg (fun o => Option.map (fun f : keys → A => f q) o) eq).trans
        (project enc probes D' q))
  simpa only [Fintype.card_coe] using (bundle probes).instability enc s

end
end FormalProof4FHE.HasteBoots.HayateOneOracle
