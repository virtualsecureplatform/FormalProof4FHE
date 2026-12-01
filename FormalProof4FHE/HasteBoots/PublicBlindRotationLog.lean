module
public import FormalProof4FHE.HasteBoots.PublicAccumulatorLog
public import FormalProof4FHE.HasteBoots.NativePBS
public import FormalProof4FHE.HasteBoots.HonestControlKeyTable
@[expose] public section

/-! Bind padded control rows and rotations to the original public key/input
across the proved equality of physical and logical ring exponents. Inactive
rows are zero padding; the executed list contains exactly the public rounds.
These are deterministic associations, not a verifier security premise. -/
namespace FormalProof4FHE.HasteBoots.PublicBlindRotationLog
noncomputable section
open NativeBlindRotation
variable {q oldLog newLog levels : ℕ}

theorem cast_injective (same : oldLog = newLog) :
    Function.Injective (PublicAccumulatorLog.cast (q := q) same) := by
  subst newLog
  exact fun _ _ equal => equal

def castControl (same : oldLog = newLog) (key : Control q (2^oldLog) levels) :
    Control q (2^newLog) levels :=
  fun source level => PublicAccumulatorLog.cast same (key source level)

theorem castControl_refl (key : Control q (2^oldLog) levels) : castControl rfl key = key := rfl

theorem castControl_roundtrip (same : oldLog = newLog) (key : Control q (2^oldLog) levels) :
    castControl same.symm (castControl same key) = key := by
  subst newLog
  rfl

def castControls (same : oldLog = newLog) (keys : Controls q (2^oldLog) levels) :
    Controls q (2^newLog) levels :=
  keys.map fun entry => (castControl same entry.1,entry.2)

theorem castControls_refl (keys : Controls q (2^oldLog) levels) : castControls rfl keys = keys := by
  induction keys with
  | nil => rfl
  | cons entry rest ih =>
    change entry :: castControls rfl rest = entry :: rest
    rw [ih]

theorem run_cast (same : oldLog = newLog) (bits : ℕ) (keys : Controls q (2^oldLog) levels)
    (initial : Cipher q (2^oldLog)) :
    PublicAccumulatorLog.cast same (run bits keys initial) =
      run bits (castControls same keys) (PublicAccumulatorLog.cast same initial) := by
  subst newLog
  rw [castControls_refl]
  rfl

variable {cells lanes rows log dimension ksLevels : ℕ}

theorem packedLength (same : cells+lanes = log) : 2^cells*(2^lanes) = 2^log := by
  rw [← Nat.pow_add,same]

theorem sourceLength {c : ℕ} (same : cells+lanes = log)
    (length : 2^c*(2^lanes) = 2^log) : 2^c*(2^lanes) = 2^(cells+lanes) := by
  simpa only [same] using length

theorem primitive (same : cells+lanes = log) (psi : ZMod q)
    (root : IsPrimitiveRoot psi (2^(log+1))) : IsPrimitiveRoot psi (2^((cells+lanes)+1)) := by
  simpa only [same] using root

/-- Original public evaluation-key rows, reindexed to the physical packing.
Rows beyond the public dimension are padding and are not executed. -/
def publicControls (same : cells+lanes = log)
    (key : NativePBS.PublicKey q (2^log) dimension levels ksLevels) :
    Fin (2^rows) → Control q (2^(cells+lanes)) levels :=
  fun position => if active : position.val < dimension then
    castControl same.symm (key.blind ⟨position.val,active⟩) else 0

theorem control_at_active (same : cells+lanes = log) (rounds : PackedAccumulatorTrace.Rounds rows)
    (count : rounds.count = dimension)
    (key : NativePBS.PublicKey q (2^log) dimension levels ksLevels) (round : Fin rounds.count) :
    publicControls same key (AccumulatorTrace.active rounds.shape round) =
      castControl same.symm (key.blind (Fin.cast count round)) := by
  have active : round.val < dimension := by simpa only [count] using round.isLt
  unfold publicControls
  split
  · rfl
  · rename_i inactive
    exact (inactive active).elim

/-- The actual public modulus-switched mask, in the physical rotation domain. -/
def publicRotations (same : cells+lanes = log) (rounds : PackedAccumulatorTrace.Rounds rows)
    (count : rounds.count = dimension) (stride : ℕ) (input : NativePBS.Inputs q dimension) :
    Fin rounds.count → Fin (2*(2^(cells+lanes))) :=
  fun round => ⟨(NativePublic.frontend (n := 2^log) stride input.1 input.2).rotations (Fin.cast count round), by
    rw [same]
    exact NativePublic.frontend_rotation_lt stride input.1 input.2 (by positivity) _⟩

theorem publicRotations_val (same : cells+lanes = log) (rounds : PackedAccumulatorTrace.Rounds rows)
    (count : rounds.count = dimension) (stride : ℕ) (input : NativePBS.Inputs q dimension)
    (round : Fin rounds.count) :
    (publicRotations same rounds count stride input round).val =
      (NativePublic.frontend (n := 2^log) stride input.1 input.2).rotations (Fin.cast count round) := rfl

/-- Every active original row and exponent appears once, in native order. -/
theorem public_list (same : cells+lanes = log) (rounds : PackedAccumulatorTrace.Rounds rows)
    (count : rounds.count = dimension) (stride : ℕ)
    (key : NativePBS.PublicKey q (2^log) dimension levels ksLevels) (input : NativePBS.Inputs q dimension) :
    castControls same (List.ofFn (fun round : Fin rounds.count =>
      (publicControls same key (AccumulatorTrace.active rounds.shape round),
        (publicRotations same rounds count stride input round).val))) =
      NativePBS.controls key (NativePublic.frontend (n := 2^log) stride input.1 input.2) := by
  subst dimension
  unfold castControls NativePBS.controls
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext round
  apply Prod.ext
  · change castControl same (publicControls same key (AccumulatorTrace.active rounds.shape round)) = key.blind round
    exact (congrArg (castControl same) (control_at_active same rounds rfl key round)).trans
      (castControl_roundtrip same.symm (key.blind round))
  · rfl

/-- The physical honest-control run is the original public blind rotation. -/
theorem public_run (same : cells+lanes = log) (rounds : PackedAccumulatorTrace.Rounds rows)
    (count : rounds.count = dimension) (bits stride : ℕ)
    (key : NativePBS.PublicKey q (2^log) dimension levels ksLevels) (input : NativePBS.Inputs q dimension) :
    PublicAccumulatorLog.cast same
      (run bits (List.ofFn (fun round : Fin rounds.count =>
        (publicControls same key (AccumulatorTrace.active rounds.shape round),
          (publicRotations same rounds count stride input round).val)))
        (PublicAccumulatorLog.cast same.symm
          (NativePBS.initial (NativePublic.frontend (n := 2^log) stride input.1 input.2)))) =
      run bits (NativePBS.controls key (NativePublic.frontend (n := 2^log) stride input.1 input.2))
        (NativePBS.initial (NativePublic.frontend (n := 2^log) stride input.1 input.2)) := by
  rw [run_cast,public_list same rounds count stride key input]
  rw [PublicAccumulatorLog.cast_roundtrip same.symm]

/-- A correct physical claim is exactly the public blind-rotation claim. -/
theorem claim_iff (same : cells+lanes = log) (rounds : PackedAccumulatorTrace.Rounds rows)
    (count : rounds.count = dimension) (bits stride : ℕ)
    (key : NativePBS.PublicKey q (2^log) dimension levels ksLevels) (input : NativePBS.Inputs q dimension)
    (claimed : Cipher q (2^log)) :
    (PublicAccumulatorLog.cast same.symm claimed =
      run bits (List.ofFn (fun round : Fin rounds.count =>
        (publicControls same key (AccumulatorTrace.active rounds.shape round),
          (publicRotations same rounds count stride input round).val)))
        (PublicAccumulatorLog.cast same.symm
          (NativePBS.initial (NativePublic.frontend (n := 2^log) stride input.1 input.2)))) ↔
    claimed = run bits (NativePBS.controls key (NativePublic.frontend (n := 2^log) stride input.1 input.2))
      (NativePBS.initial (NativePublic.frontend (n := 2^log) stride input.1 input.2)) := by
  constructor
  · intro equal
    have transported := congrArg (PublicAccumulatorLog.cast same) equal
    simpa only [PublicAccumulatorLog.cast_roundtrip,public_run same rounds count bits stride key input] using transported
  · intro equal
    apply cast_injective same
    simpa only [PublicAccumulatorLog.cast_roundtrip,public_run same rounds count bits stride key input] using equal

end
end FormalProof4FHE.HasteBoots.PublicBlindRotationLog
