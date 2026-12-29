module
public import FormalProof4FHE.HasteBoots.HayateRustCells

@[expose] public section
/-!
# Preservation of values in the current Rust stack frame
-/
namespace FormalProof4FHE.HasteBoots.HayateRustFrozen

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method}
    {p : HayateRustAssignments.Program} {pc dst bits n : Nat} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
variable {bank : Bank α} {slot : Option Nat} {returned : Value α} {w : Option Term}
    {op : Instruction} {bits' : Nat}
def initial (p : HayateRustAssignments.Program) (a : Call α) : Bank α :=
  fun d => if d ∈ p.inputs then some (.plain (a.arg (d-1))) else none

def calculate (model : Model α) (a : Call α) (bank : Bank α) (returned : Value α)
    (t : Term) : Option (Cell α) :=
  if ∀ i ∈ dependencies t, (bank i).isSome = true then
    some (compute model a bank returned t)
  else none

def assign (model : Model α) (a : Call α) (op : Instruction) (w : Option Term)
    (bank : Bank α) (returned : Value α) : Bank α :=
  match output op with
  | none => bank
  | some d => fun i => if i = d then w.bind (calculate model a bank returned) else bank i

def Extends (bits : Nat) (j : Journal α) (r : Local α) :=
  ∀ i, bits.testBit i = true → fetch j i = r i

/-- A bank of computed cells has the same contents for every
    completion of the return map that agrees on the frozen slots. -/
structure Stable (model : Model α) (a : Call α) (bits : Nat) (j : Journal α)
    (f : Locals) (bank : Bank α) : Prop where
  possible : Possible bits j
  frozen : ∀ r, Extends bits j r → bank = concretize model a r f

/-- The distinguished return register can be read only as the result
    of this call. The slot number is solely a certificate index. -/
def Immediate (bits : Nat) (j : Journal α) (slot : Option Nat) (returned : Value α) :=
  ∀ i, slot = some i → bits.testBit i = true ∧ fetch j i = returned

theorem immediate_none : Immediate bits j none returned := by intro i h; cases h

theorem initial_correct :
    Stable model a bits (fun _ => none) (start p) (initial p a) := by
  constructor
  · intro i v hv; cases hv
  · intro r _
    funext d
    simp only [initial,concretize,start]
    split <;> rfl

theorem Stable.now (st : Stable model a bits j f bank) :
    bank = concretize model a (fetch j) f :=
  st.frozen _ (fun _ _ => rfl)

theorem Stable.join (st : Stable model a bits j f bank) (sub : subset bits bits' = true) :
    Stable model a bits' j f bank :=
  ⟨st.possible.enlarge sub, fun r h => st.frozen r (fun i hi => h i (included sub hi))⟩

theorem Stable.call (st : Stable model a bits j f bank) (ok : canWrite p m bits ref = true)
    (pass : Bool) (c : Call α) :
    Stable model a (push m bits ref.letter) (if pass then record m j ref c else j) f bank ∧
    Immediate (push m bits ref.letter) (if pass then record m j ref c else j)
      (if (m.sites ref.letter).once then some ref.letter else none)
      (if pass then c.out else .fields []) := by
  have fresh : (m.sites ref.letter).once = true → bits.testBit ref.letter = false := by
    intro used
    simpa only [canWrite,used,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp ok).2
  have forward : ∀ i, bits.testBit i = true → (push m bits ref.letter).testBit i = true := by
    intro i hi
    unfold push
    split <;> simp [hi]
  constructor
  · constructor
    · split
      · exact st.possible.pushed _ _ _
      · exact fun i v hi => forward i (st.possible _ _ hi)
    · intro r h
      refine st.frozen r (fun i hi => ?_)
      have later := h i (forward i hi)
      cases pass
      · exact later
      · have eq : record m j ref c i = j i := by
          rw [record]
          split
          next yes =>
            obtain ⟨used,same⟩ := Bool.and_eq_true_iff.mp yes
            rw [beq_iff_eq.mp same,fresh used] at hi
            cases hi
          · rfl
        simpa only [ite_true,fetch,eq] using later
  · intro i h
    split at h
    next used =>
      cases h
      constructor
      · simp [push,used]
      · cases pass
        · have missing : j ref.letter = none := by
            cases h : j ref.letter with
            | none => rfl
            | some v =>
              have possible := st.possible _ _ h
              rw [fresh used] at possible
              contradiction
          simp [fetch,missing]
        · simp [fetch,record,used]
    · cases h
theorem calculated {r : Local α} {t : Term} (bound : Extends bits j r)
    (saved : Immediate bits j slot returned) (ok : correct slot (some t) = true) :
    calculate model a (concretize model a r f) returned t =
      (expression f t).map (realize model a r) := by
  have h : compute model a (concretize model a r f) returned t =
      realize model a r (resolve (visible f) t) := by
    cases t <;> try exact computed ok
    case ret i =>
      have eq : slot = some i := beq_iff_eq.mp ok
      obtain ⟨frozen,held⟩ := saved i eq
      rw [← held,bound _ frozen]
      rfl
  have same : (∀ i ∈ dependencies t, ((concretize model a r f) i).isSome = true) ↔
      initialized f t := by simp only [initialized,concretize,Option.isSome_map]
  unfold calculate expression
  simp only [same,h]
  split <;> rfl

theorem Stable.write (st : Stable model a bits j f bank) (saved : Immediate bits j slot returned)
    (ok : correct slot w = true) :
    Stable model a bits j (update op w f) (assign model a op w bank returned) := by
  refine ⟨st.possible,fun r he => ?_⟩
  rw [st.frozen r he,assign,update]
  cases output op with
  | none => rfl
  | some d =>
    funext i
    by_cases eq : i = d
    · subst i
      cases w with
      | none => simp [concretize]
      | some t =>
        simpa only [Option.bind_some,↓reduceIte,concretize] using
          calculated (f := f) (model := model) (a := a) he saved ok
    · simp [concretize,eq]
end
end FormalProof4FHE.HasteBoots.HayateRustFrozen
