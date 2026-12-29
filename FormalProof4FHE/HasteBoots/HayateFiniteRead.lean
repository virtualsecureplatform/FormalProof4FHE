module
public import FormalProof4FHE.HasteBoots.HayateXofReader

@[expose] public section
/-!
# Finite witnesses for accepting stream computations

A different finite number of bytes may suffice for each
accepted execution. Neither rejection nor nontermination needs
a finite witness. The integrand for any error determined by
acceptance and the returned claim is measurable and integrable.
-/
namespace FormalProof4FHE.HasteBoots.HayateFiniteRead

open InputIndexedOracle (World Byte block law)
open HayateByteDomain (D X bytes)
open HayateClean (Work)
open HayateProfiles (Tape)
open HayateWave (mass cut)
open HayateLong (Address Suffix Circuit extra)
open HayateByteCalls (tapes)
open HayateXofReader (Verifier run)
open MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

abbrev Prefix (n k : ℕ) := Address n → Fin k → Byte

def takeBytes (n k : ℕ) (w : World) : Prefix n k := fun x => block w (bytes n x) 0 k

def Witness (n : ℕ) (test : World → Prop) :=
  ∀ w, test w → ∃ k, ∀ y, takeBytes n k y = takeBytes n k w → test y

variable {m n k : ℕ} {S B Z C : Type}

theorem measurable {test : World → Prop} (h : Witness n test) :
    MeasurableSet {w | test w} := by
  let good (k : ℕ) : Set (Prefix n k) :=
    {a | ∀ y, takeBytes n k y = a → test y}
  have eq : {w | test w} = ⋃ k, takeBytes n k ⁻¹' good k := by
    ext w
    change test w ↔ _
    rw [Set.mem_iUnion]
    exact ⟨h w,fun ⟨_,e⟩ => e w rfl⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro k
  have mp : Measurable (takeBytes n k) := Measurable.of_eval fun i =>
    InputIndexedOracle.block_measurable _ _ _
  exact mp (Set.to_countable (good k)).measurableSet

variable (v : Verifier n S) (steps : ℕ) (init : Z → S) (verify : S → Prop) (claim : S → C)

def Finishes :=
  ∀ w z, let s := run v w (init z) steps
    verify s → ∃ k, ∀ y, takeBytes n k y = takeBytes n k w →
      let t := run v y (init z) steps
      verify t ∧ claim t = claim s

theorem witnessed (done : Finishes v steps init verify claim) (bad : C → Prop) (z : Z) :
    Witness n (fun w => let s := run v w (init z) steps
      verify s ∧ bad (claim s)) := by
  rintro w ⟨pass,err⟩
  obtain ⟨k,h⟩ := done w z pass
  refine ⟨k,fun y eq => ⟨(h y eq).1,?_⟩⟩
  rw [(h y eq).2]
  exact err

variable [Fintype B] [DecidableEq B] (p : Circuit n k B) (q : ℕ)
    (test : World → Work (D n) (X n) B → Prop)

def cost (w : World) := mass (cut (test w) (HayateLong.run p w q))

theorem integrable (h : ∀ z, Witness n (fun w => test w z)) :
    Integrable (cost p q test) law := by
  let flags : World → Work (D n) (X n) B → Bool :=
    fun w z => if test w z then true else false
  have mf : Measurable flags := Measurable.of_eval fun z =>
    Measurable.ite (measurable (h z)) measurable_const measurable_const
  let A := (Work (D n) (X n) B → Bool) × (Suffix n k → Byte) × (Address n → Tape)
  let data : World → A := fun w => (flags w, w ∘ extra n k, tapes n w)
  have md : Measurable data := by
    refine mf.prodMk (Measurable.prodMk ?_ ?_)
    · exact Measurable.of_eval fun j => measurable_pi_apply (extra n k j)
    unfold tapes HayateLaw.table InputIndexedOracle.shake
    fun_prop
  let value : A → ℝ := fun a => mass (cut (fun z => a.1 z = true)
    (HayateReversible.run (HayateLong.short p a.2.1) a.2.2 q))
  have eq : cost p q test = value ∘ data := by
    funext w
    simp only [cost,value,data,Function.comp_apply,HayateLong.exact,flags,ite_eq_left_iff,
      Bool.false_eq_true,imp_false,not_not]
  rw [eq]
  have i : Integrable value (law.map data) := Integrable.of_finite
  exact i.comp_measurable md

end
end FormalProof4FHE.HasteBoots.HayateFiniteRead
