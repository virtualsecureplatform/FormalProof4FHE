module
public import FormalProof4FHE.HasteBoots.HayateArchiveTapes

@[expose] public section
/-!
# From successful reads to the role's exact challenge values

The result holds for the variable-length loop at each recorded
address before the end of the schedule, outside the charged
shortage. It includes the base-vector challenges and the sextic
extension coefficients, with their native order and word values.
-/
namespace FormalProof4FHE.HasteBoots.HayateReply

open InputIndexedOracle (World Input bytes block)
open NativeTranscript (Transcript)
open NativeFieldVector (State)
open NativeFieldAssembly (coefficients assemble)
open HayateCollector (prime)
open HayateFieldRequest (address tape status out)
open HayateStreamField (read)
open HayateProfiles (Tape)
open HayateCoins (vector)
open HayateQuantumFold (scalar)
open HayateGoldSix (K basis)
open HayateByteDomain (D left)
open HayateArchive (book table calls flagged)
open HayateRetries (Early raw)
open HayateXofReader (Verifier)
open HayateStops (short)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

variable {m : ℕ} {S : Type} (w : World)

structure Available (w : World) (x : Input) (u : Tape) : Prop where
  block_eq : u = block w x 0 (576*8)
  enough : ¬ short u

theorem active (v : Verifier m S) (z : S) (j : ℕ) (a b : List Bool)
    (safe : ¬ flagged a b (book v w z j)) {d : D m}
    (early : Early a b (calls (book v w z j)) d) :
    Available w (left m d) (table (book v w z j) d) := by
  refine ⟨?_,fun h => safe ⟨d,early,.inl h⟩⟩
  have h := HayateArchive.mem _ _ early
  rw [HayateArchive.list] at h
  rw [HayateArchive.read _ _ _ _ h,HayateRetries.actual]

variable (s : Transcript) (a : Input) (n : ℕ) {u : Tape}

theorem field (h : Available w (address s a n) u) (bound : n ≤ 548) :
    ∃ r, read w s a n = some r ∧ r = out w s a n ∧
      ∃ len : r.values.length = n,
        HayateTape.read n u = some (coefficients prime n r.values len) := by
  have yes : HayateTape.read n u ≠ none :=
    fun no => h.enough (HayateStops.shortage bound no)
  have eq : u = tape w s a n := h.block_eq
  rw [eq] at yes ⊢
  refine ⟨_,HayateStreamField.on_tape w s a n yes,rfl,?_⟩
  unfold out
  cases e : status w s a n with
  | suspended r => exact False.elim (yes ((HayateFieldRequest.suspended w s a n).mpr ⟨_,e⟩))
  | finished r z => exact HayateFieldRequest.completed w s a n e

theorem words (h : Available w (address s a n) u) (bound : n ≤ 548) {r : State}
    (result : read w s a n = some r) :
    ∃ len : r.values.length = n, vector n u = coefficients prime n r.values len ∧
      ∀ i : Fin n, (vector n u i).val =
        (BitVec.ofNat 64 (r.values[i.val]'(by omega))).toNat := by
  obtain ⟨t,e,_,len,same⟩ := field _ _ _ _ h bound
  obtain rfl := Option.some.inj (e.symm.trans result)
  have ok (x : ℕ) (hx : x ∈ t.values) : x < prime := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    exact (HayateWordLoop.canonical _ _ _ _ e i hi).1
  refine ⟨len,?_,?_⟩
  · rw [vector,same,Option.getD_some]
  intro i
  rw [vector,same,Option.getD_some]
  exact (NativeFieldAssembly.coefficients_canonical prime _ _ len ok i).trans
    (HayateWordLoop.canonical _ _ _ _ e _ (by omega)).2.symm

theorem sextic (h : Available w (address s a (1*6)) u) {r : State}
    (result : read w s a (1*6) = some r) :
    ∃ len : r.values.length = 1*6, scalar u = assemble basis 1 r.values len 0 ∧
      ∀ i : Fin 6, (basis.equivFun (scalar u) i).val =
        (BitVec.ofNat 64 (r.values[i.val]'(by omega))).toNat := by
  obtain ⟨t,e,_,len,same⟩ := field _ _ _ _ h (by decide)
  obtain rfl := Option.some.inj (e.symm.trans result)
  have eq : scalar u = assemble basis 1 t.values len 0 := by
    rw [scalar,HayateTape.sextic,same]
    rfl
  refine ⟨len,eq,?_⟩
  intro i
  obtain ⟨_,value,coord⟩ := words w s a (1*6) h (by decide) e
  have yi := coord i
  rw [eq,assemble,HayateGoldSix.assemble_index]
  rw [value] at yi
  exact yi

theorem receipt (h : Available w (address s a n) u) (bound : n ≤ 548) {r : State}
    (result : read w s a n = some r) :
    r.phase.consumed = bytes w (address s a n) 0 r.phase.consumed.length ∧
    r.phase.consumed.length ≤ 4608 ∧
    CanonicalTranscriptSampler.rustFieldReceipt w [] r.chunks =
      NativeTranscript.receipt w r.phase.consumed := by
  obtain ⟨t,e,eq,_⟩ := field _ _ _ _ h bound
  have ht := (Option.some.inj (result.symm.trans e)).trans eq
  rw [ht]
  have len := HayateFieldRequest.consumed w s a n
  exact ⟨len.1,len.2.1,HayateWordLoop.receipt _ _ _ _⟩

end
end FormalProof4FHE.HasteBoots.HayateReply
