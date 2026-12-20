module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Protocol
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Encoding
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Setup
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Rows

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13Security
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirDynamicScript (Salt Plan Slot Op Reply bit)
open WhirDynamicGame (Game Entry Registry Realization advance decideReply)
open WhirHonestStreamDesign (Request)
open WhirDynamicLifetime (valid protectedRun)
open WhirConcreteV13Profile (config)
open WhirMultiComplete (Job)
open WhirHonestAdaptivePlan (cost value)
open WhirDynamicLocal (packet roots publish)
open WhirConcreteV13Protocol (Command Pads Client prove verify sound complete encode compile result)
open WhirConcreteV13Key (Coins)
open WhirConcreteV13Setup (setup)
open WhirConcreteV13Encoding (slot salt)
open WhirDynamicSecurity (experiment realize)
open WhirDynamicJoint (reserve)
open WhirDynamicCharge (price)
open scoped Classical
noncomputable section

variable (t : Trusted) {n : ℕ} (coins : Fin n → Pads) (z : Realization n)

def obligation (a : Pads) (u : Slot) : Entry → Command → Prop
  | none, .register xy => valid t config u none (encode a (.register xy)) ∧
      ∃ q, prove t a xy u = some q ∧ verify t a xy u q = bit true
  | some (j,s,p), .submit q =>
    decideReply t config u (some (j,s,p)) (.submit q) = bit true →
      q.table.design.claim = WhirDynamicBinding.statement t j (result t j)
  | _, _ => True

theorem correctStep (a : Pads) (u : Slot) (e : Entry) (cmd : Command)
    (ok : valid t config u e (encode a cmd)) : obligation t a u e cmd := by
  rcases e with _|⟨j,s,p⟩ <;> cases cmd <;> simp only [obligation]
  · exact ⟨ok,complete _ _ _ _ ok⟩
  · exact sound _ _ _ _ _ _ ok

def safe : Client n → Registry n → (Fin n → ℕ) → Prop
  | .stop, _, _ => True
  | .step i cmd f, d, limit =>
    let op := encode (coins i) cmd
    let r := decideReply t config (z i) (d i) op
    let k := price t config (z i) (d i) op
    k ≤ limit i → obligation t (coins i) (z i) (d i) cmd ∧
      safe (f r) (Function.update d i (advance (d i) op r))
        (Function.update limit i (limit i - k))

theorem refineRun (g : Client n) (d : Registry n) (limit : Fin n → ℕ)
    (h : protectedRun t config z (compile coins g) d limit) :
    safe t coins z g d limit := by
  induction g generalizing d limit with
  | stop => trivial
  | step i cmd f ih =>
    intro paid
    exact ⟨correctStep _ _ _ _ _ (h paid).1,ih _ _ _ (h paid).2⟩

variable (a : Coins) (fit : n ≤ 2^64) (attack : Trusted → Client n)

def failure (limit : Fin n → ℕ) : Set ((Fin n → Salt) × World) :=
  {x | let w := WhirConcreteV13Setup.split x
       let pk := setup a w.1
       ¬ safe pk coins (realize (slot fit) salt w.2) (attack pk) (fun _ => none) limit}

theorem security (limit : Fin n → ℕ) (W : ℕ) (budget : reserve limit ≤ W) :
    experiment n (failure coins a fit attack limit) ≤ (W : ENNReal) / 2^128 := by
  let E := fun pk : Trusted => {y : (Fin n → Salt) × World |
    ¬ protectedRun pk config (realize (slot fit) salt y)
      (compile coins (attack pk)) (fun _ => none) limit}
  refine (measure_mono ?_).trans (WhirConcreteV13Setup.integrate a
    (WhirDynamicFiber.iid WhirDynamicScript.coins n) E _ ?_)
  · intro x bad h
    exact bad (refineRun _ _ _ _ _ _ h)
  · intro p
    exact WhirDynamicLifetime.security _ config (slot fit) salt _ limit W budget

theorem lifetime (limit : Fin n → ℕ) (budget : reserve limit ≤ 2^48) :
    experiment n (failure coins a fit attack limit) ≤ 1 / 2^80 := by
  refine (security coins a fit attack limit _ budget).trans (le_of_eq ?_)
  rw [Nat.cast_pow,Nat.cast_ofNat,ENNReal.div_eq_div_iff
    (by positivity) (by finiteness) (by positivity) (by finiteness),mul_one,← pow_add]

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13Security
