module
public import FormalProof4FHE.HasteBoots.HayateOutcome
public import FormalProof4FHE.HasteBoots.InputIndexedOracle

@[expose] public section
/-!
# The ideal byte law gives the uniform joint table

Each table entry uses the first 4608 SHAKE bytes at its encoded
input. For every finite injective encoding, integration over the
existing byte-indexed world equals the finite query experiment.
Repeated reads and restarts use the same coordinates.
-/
namespace FormalProof4FHE.HasteBoots.HayateLaw

open InputIndexedOracle (Input Byte World Coordinate law shake block bytes)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateAverage (mean)
open HayateRandomTape (Table)
open HayateWave (mass cut)
open HayateReversible (Circuit Event probability run)
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

variable {I A D X R : Type}

theorem average [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (v : A → ℝ) : (∫ a, v a ∂uniformOn Set.univ) = mean v := by
  rw [integral_fintype Integrable.of_finite,mean,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul,Measure.real,uniformOn_univ,Measure.count_singleton,ENNReal.toReal_div,
    ENNReal.toReal_one,ENNReal.toReal_natCast,one_div,mul_comm]

variable (enc : I ↪ Input)

def table (w : World) (i : I) : Tape := fun j => shake w (enc i) j.val

def coord (u : I × Fin (576*8)) : Coordinate := .inl (enc u.1,u.2.val)

theorem distinct : Function.Injective (coord enc) := by
  intro u v eq
  have h := Prod.mk.inj (Sum.inl.inj eq)
  exact Prod.ext (enc.injective h.1) (Fin.ext h.2)

theorem onto (t : I → Tape) : ∃ w, table enc w = t := by
  let u := Function.extend (coord enc) (fun a => t a.1 a.2) (fun _ => 0)
  refine ⟨u,?_⟩
  funext i j
  exact (distinct enc).extend_apply (fun a => t a.1 a.2) (fun _ => 0) (i,j)

theorem whole (w : World) (i : I) : table enc w i = block w (enc i) 0 (576*8) := by
  funext j
  simp [table,block]

theorem digest (w : World) (i : I) :
    (HayateRandomTape.split (table enc w i)).1 = block w (enc i) 0 64 := by
  funext j
  rw [HayateRandomTape.leading]
  simp [table,block]

theorem slice (w : World) (i : I) (off len : ℕ) (fits : off+len ≤ 576*8) :
    bytes w (enc i) off len =
      List.ofFn (fun j : Fin len => table enc w i ⟨off+j.val,by omega⟩) := rfl

theorem uniform [Fintype I] [DecidableEq I] (v : (I → Tape) → ℝ) :
    (∫ w, v (table enc w) ∂law) = mean v := by
  let read : World → I × Fin (576*8) → Byte := fun w a => w (coord enc a)
  let e : (I × Fin (576*8) → Byte) ≃ (I → Tape) := Equiv.curry _ _ _
  have h : Measurable read := Measurable.of_eval fun a => measurable_pi_apply _
  have hv := (measurable_of_countable (v ∘ e)).stronglyMeasurable
  change (∫ w, (v ∘ e) (read w) ∂law) = _
  rw [← integral_map_of_stronglyMeasurable h hv]
  have eq : law.map read = uniformOn Set.univ :=
    InputIndexedOracle.finite_coordinates_uniform _ (distinct enc)
  rw [eq,average]
  exact (HayateRandomTape.reindex e.symm v).symm

variable [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (code : D ⊕ X ↪ Input) (p : Circuit D X R) (q : ℕ)

def experiment (e : Event D X R) :=
  ∫ w, mass (cut (e (table code w)) (run p (table code w) q)) ∂law

theorem exact (e : Event D X R) : experiment code p q e = probability p q e :=
  uniform code (fun t => mass (cut (e t) (run p t q)))

end
end FormalProof4FHE.HasteBoots.HayateLaw
