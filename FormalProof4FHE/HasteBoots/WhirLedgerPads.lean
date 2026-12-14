module
public import FormalProof4FHE.HasteBoots.WhirStageWeights

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLedgerPads
open WhirGoldFour (K basis)
open NativeFields (Goldilocks)
open WhirStageWeights WhirAuxLinear WhirOtp
open scoped Classical
noncomputable section

/-- Successful dimension checks give four coordinates for each coefficient. -/
structure Blinded where
  terms : List (ℕ × (Fin 4 → Goldilocks))
  rhs : Fin 4 → Goldilocks

def encode (ts : Terms) (rhs : K) : Blinded :=
  ⟨ts.map (fun e => (e.1,basis.equivFun e.2)),basis.equivFun rhs⟩

def register (chk : Blinded) : Equation :=
  otp ((chk.terms.map fun e => (e.1,basis.equivFun.symm e.2)).filter
    fun e => decide (e.2 ≠ 0)) (basis.equivFun.symm chk.rhs)

def keep (ts : Terms) := ts.filter fun e => decide (e.2 ≠ 0)

theorem decode (ts : Terms) (rhs : K) : register (encode ts rhs) = otp (keep ts) rhs := by
  simp [register,encode,List.map_map,Function.comp_def,keep]

theorem drop_zero (a : Memory) (ts : Terms) : eval a (keep ts) = eval a ts := by
  induction ts with
  | nil => rfl
  | cons e ts ih =>
    by_cases h : e.2 = 0 <;> simp [keep,eval,h] at ih ⊢ <;> exact ih

theorem registered (a g : Memory) (ts : Terms) (rhs : K) :
    (register (encode ts rhs)).value a g = 0 ↔ Check a ts rhs := by
  rw [decode,otp_value,← recorded]
  simp only [WhirOtp.residual,LinearEquiv.symm_apply_apply]
  change -rhs + eval a (keep ts) = 0 ↔ -rhs + eval a ts = 0
  rw [drop_zero]

def ledger (before : List Equation) (checks : List Blinded) (after : List Equation) :=
  before ++ checks.map register ++ after

theorem recover {a g : Memory} {before after : List Equation} {checks : List Blinded}
    (ok : ∀ i, ((ledger before checks after).get i).value a g = 0)
    {ts : Terms} {rhs : K} (h : encode ts rhs ∈ checks) : Check a ts rhs := by
  have mem : register (encode ts rhs) ∈ ledger before checks after :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
  exact (registered a g ts rhs).mp (hi ▸ ok i)

theorem pads {a g : Memory} {before after : List Equation} {checks : List Blinded}
    (ok : ∀ i, ((ledger before checks after).get i).value a g = 0)
    {s l : ℕ} (off : ℕ) (beta : K) (xs : ℕ → Fin s → Terms) (v : Fin l → K) (rhs : K)
    (h : encode (wire off beta xs v) rhs ∈ checks) :
    rhs = pad a off + ∑ i, v i * rowPad a beta xs i.val :=
  (check_iff _ _ _ _ _ _).mp (recover ok h)

end
end FormalProof4FHE.HasteBoots.WhirLedgerPads
