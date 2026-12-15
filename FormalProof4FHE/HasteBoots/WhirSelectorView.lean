module
public import FormalProof4FHE.HasteBoots.WhirSelectionBits

@[expose] public section
/-! Restrict the bits delivered to selector continuations, leaving the
recorded oracle replies and the selected verifier's oracle intact. -/
namespace FormalProof4FHE.HasteBoots.WhirSelectorView
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Trace Case seen)
open WhirSelectionBias (eligible possible paths)
open WhirSelectionBits (live)
open WhirSharedMachine (shared)
open OracleProgram (Program run)
open scoped Classical
noncomputable section

def low (n : ℕ) (x : Byte) : Byte :=
  ⟨x.val % 2^n,(Nat.mod_le _ _).trans_lt x.isLt⟩

variable (width : Coordinate → ℕ)

def project (w : World) : World := fun c => low (width c) (w c)

def slice (x : Input) (off n : ℕ) (xs : Input) : Input :=
  List.ofFn fun i : Fin n =>
    low (width (.inl (x,off+i.val))) (xs[i.val]?.getD 0)

theorem slice_bytes (w : World) (x : Input) (off n : ℕ) :
    slice width x off n (bytes (shared w) x off n) =
      bytes (shared (project width w)) x off n := by
  simp only [slice,bytes]
  apply congrArg List.ofFn
  funext i
  simp only [List.getElem?_ofFn,i.isLt,↓reduceDIte,Fin.eta,Option.getD_some]
  rfl

variable {A : Type}

/-- Hash positions use the same coordinate as bytes 0 through 63. -/
def restrict : Program A → Program A
  | .pure a => .pure a
  | .start x next => .start x (restrict next)
  | .read x off n next => .read x off n fun xs => restrict (next (slice width x off n xs))
  | .hash x next => .hash x fun d =>
      restrict (next fun i => low (width (.inl (x,0+i.val))) (d i))

theorem result (p : Program A) (w : World) :
    (run (restrict width p) (shared w)).run.1 =
      (run p (shared (project width w))).run.1 := by
  induction p with
  | pure => rfl
  | start x next ih => exact ih
  | read x off n next ih =>
    change (run (restrict width (next (slice width x off n (bytes (shared w) x off n))))
        (shared w)).run.1 =
      (run (next (bytes (shared (project width w)) x off n)) (shared (project width w))).run.1
    rw [slice_bytes,ih]
  | hash x next ih => exact ih (sha512 (shared (project width w)) x)

theorem replace (w : World) (c : Coordinate) (x y : Byte)
    (same : x.val % 2^(width c) = y.val % 2^(width c)) :
    project width (Function.update w c x) = project width (Function.update w c y) := by
  funext d
  by_cases eq : d = c
  · subst d
    simp only [project,Function.update_self]
    exact Fin.ext same
  simp [project,eq]

variable (pick : Program Case)

/-- The low-bit dependence condition follows from the reader semantics.
The original verifier still runs with the full shared oracle. -/
theorem risk (k : ℕ)
    (small : ∀ r ∈ possible (restrict width pick), ∀ l ∈ paths (restrict width pick) r,
      live (restrict width pick) r l → ∑ c ∈ WhirSelectionBits.shared r l, width c ≤ k) :
    law (WhirLogSelection.failure (restrict width pick)) ≤ (2 : ENNReal)^k * (1 / 2^80) := by
  refine WhirSelectionBits.low_bits _ k (fun _ => width) small ?_
  intro r _ c _ _ x same w h
  simp only [eligible,Set.mem_ofPred_eq,result] at h ⊢
  rw [replace width w c _ _ same]
  exact h

/-- A public bit budget over the failed verification log suffices even
when the selector repeats a read or changes the next address. -/
theorem by_log (k : ℕ)
    (small : ∀ r ∈ possible (restrict width pick), ∑ c ∈ seen r, width c ≤ k) :
    law (WhirLogSelection.failure (restrict width pick)) ≤ (2 : ENNReal)^k * (1 / 2^80) := by
  apply risk
  intro r hr l _ _
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
    (fun _ _ _ => Nat.zero_le _)).trans (small r hr)

/-- A finite public support removes the need to inspect any failed log. -/
theorem supported (s : Finset Coordinate) (outside : ∀ c ∉ s, width c = 0) :
    law (WhirLogSelection.failure (restrict width pick)) ≤
      (2 : ENNReal)^(∑ c ∈ s, width c) * (1 / 2^80) := by
  apply by_log
  intro r _
  have eq : ∑ c ∈ seen r ∩ s, width c = ∑ c ∈ seen r, width c := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro c hc no
    exact outside c fun h => no (Finset.mem_inter.mpr ⟨hc,h⟩)
  rw [← eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => Nat.zero_le _

/-- A projection can be used only for analysis. It suffices that the
original selector's possible failures are preserved under projection. -/
theorem comparison (keep : ∀ w : World,
    (run pick (shared w)).run.1.residual ⊆
      (run pick (shared (project width w))).run.1.residual) :
    WhirLogSelection.failure pick ⊆ WhirLogSelection.failure (restrict width pick) := by
  intro w hw
  obtain ⟨r,mem,hit⟩ := (WhirSelectionBias.covered_iff (run pick (shared w)).run.1 w).mp hw
  change w ∈ (run (restrict width pick) (shared w)).run.1.missed
  rw [result,WhirSelectionBias.covered_iff]
  exact ⟨r,keep w mem,hit⟩

theorem original (k : ℕ)
    (keep : ∀ w : World, (run pick (shared w)).run.1 =
      (run pick (shared (project width w))).run.1)
    (small : ∀ r ∈ possible (restrict width pick), ∀ l ∈ paths (restrict width pick) r,
      ∑ c ∈ WhirSelectionBits.shared r l, width c ≤ k) :
    law (WhirLogSelection.failure pick) ≤ (2 : ENNReal)^k * (1 / 2^80) := by
  refine (MeasureTheory.measure_mono (comparison width pick ?_)).trans
    (risk width pick k (fun r hr l hl _ => small r hr l hl))
  intro w
  rw [keep w]

/-- Even if only one bit of a hash controls all subsequent choices,
the selector can issue arbitrarily many queries. -/
theorem one_bit (c : Coordinate)
    (keep : ∀ w : World, (run pick (shared w)).run.1 =
      (run pick (shared (project (fun i => if i = c then 1 else 0) w))).run.1) :
    law (WhirLogSelection.failure pick) ≤ 1 / 2^79 := by
  let one : Coordinate → ℕ := fun i => if i = c then 1 else 0
  have sub := comparison one pick (fun w => by rw [show (run pick (shared w)).run.1 =
    (run pick (shared (project one w))).run.1 from keep w])
  have bound := (MeasureTheory.measure_mono sub).trans
    (supported one pick {c} (fun i hi => by simpa [one] using hi))
  simp only [Finset.sum_singleton,one,↓reduceIte,pow_one] at bound
  refine bound.trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirSelectorView
