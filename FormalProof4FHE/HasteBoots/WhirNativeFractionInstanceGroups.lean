module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskMeter

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceGroups
open InputIndexedOracle (World)
open WhirCacheAgreement (Commitments)
open WhirGroupSlots (Row Info Key Table Accepted key fill empty put)
open WhirProofProgram (prepare binding each ensure)
open WhirHonestSlots (accepted)
open WhirHonestMasked (count)
open WhirHonestLoop (Run)
open scoped Classical
noncomputable section

def groups (c : Commitments) : Info := fun i => ⟨c.roots i,0,1⟩

variable (c : Commitments)

theorem slot (i : Row) : key (groups c) i = .inl i := by
  exact ite_eq_left rfl

theorem exist : ∃ t, Accepted (groups c) t := by
  apply accepted
  refine ⟨fun _ => show 0 < (1:ℕ) by decide,fun _ _ _ => rfl,?_,?_⟩
  · intro i j eq _
    simpa only [slot,Sum.inl.injEq] using eq
  · intro i j lt
    change j < 1 at lt
    exact ⟨i,rfl,show 0 = j by omega⟩

theorem keys {t : Table} (h : Accepted (groups c) t) :
    t.keys = [.inl 0,.inl 1,.inl 2,.inl 3] := by
  have step {a : Table} {i : Row} {xs : List Row}
      (run : fill (groups c) a (i::xs) = some t) :
      fill (groups c) (put (groups c) a i) xs = some t := by
    rw [fill] at run
    split at run
    · assumption
    · contradiction
  have run := h.1
  rw [show List.ofFn (id : Row → Row) = [0,1,2,3] by rfl] at run
  have last := step (step (step (step run)))
  rw [fill,Option.some.injEq] at last
  rw [← last]
  simp [put,slot,empty,show (1:Row) ≠ 0 by decide,show (2:Row) ≠ 0 by decide,
    show (2:Row) ≠ 1 by decide,show (3:Row) ≠ 0 by decide,show (3:Row) ≠ 1 by decide,
    show (3:Row) ≠ 2 by decide]

theorem length : count (groups c) = 4 := by
  obtain ⟨t,h⟩ := exist c
  rw [count,h.1]
  exact congrArg List.length (keys c h)

theorem prepared {t : Table} (h : Accepted (groups c) t) :
    prepare (groups c) c 4 = .pure (some t) := by
  have good : WhirProofProgram.filled t ∧ 4 = t.keys.length :=
    ⟨(WhirHonestPrepare.full t).mpr h.2,(congrArg List.length (keys c h)).symm⟩
  have nohash (i : Row) : binding (groups c) c i = .pure (some ()) := by
    rw [binding,ite_eq_left (show ((groups c i).count.val = 1 ∧
      (groups c i).slot.val = 0) from ⟨rfl,rfl⟩),ensure,ite_eq_left (show (groups c i).tree = c.roots i by rfl)]
  have all (xs : List Row) : each (binding (groups c) c) xs = .pure (some ()) := by
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [each,nohash,ih]; rfl
  simp only [prepare,h.1,ensure,ite_eq_left good,all]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceGroups
