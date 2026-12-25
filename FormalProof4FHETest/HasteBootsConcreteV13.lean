module
import all FormalProof4FHE.HasteBoots.WhirConcreteV13Pooled

namespace FormalProof4FHE.HasteBoots.ConcreteV13Audit
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Reply Slot)
open WhirConcreteV13Protocol (Client Pads Pair)
open WhirHonestStreamDesign (Request)
open WhirConcreteV13Key (Coins)
open WhirHonestNativePublic (Trusted)
open WhirDynamicSecurity (experiment)
open scoped Classical
noncomputable section

def switchBack (p : OracleProgram.Program Input) (first : Pair)
    (second : Reply → Reply → Pair) (make : Reply → Reply → Request) : Client 2 :=
  .step 1 (.query 0 true p) fun probe =>
  .step 0 (.register first) fun a =>
  .step 0 (.submit (make probe a)) fun b =>
  .step 1 (.register (second probe b)) fun d =>
  .step 1 (.submit (make b d)) fun e =>
  .step 0 (.submit (make a e)) fun _ => .stop

example (a : Coins) (pads : Fin 2 → Pads) (p : OracleProgram.Program Input)
    (first : Trusted → Pair) (second : Reply → Reply → Pair) (make : Reply → Reply → Request) :
    experiment 2 (WhirConcreteV13Pooled.failure pads a (by decide)
      (fun t => switchBack p (first t) second make) (2^48)) ≤ 1 / 2^80 :=
  WhirConcreteV13Pooled.lifetime _ _ _ _

example (t : Trusted) (u : Slot) (pads : Pads) (xy : Pair) :
    WhirPooledLedger.fee t WhirConcreteV13Profile.config u none
      (WhirConcreteV13Protocol.encode pads (.register xy)) = 2 := rfl

variable {n : ℕ} (a : Coins) (pads : Fin n → Pads) (fit : n ≤ 2^64)
    (attack : Trusted → Client n)

open TranscriptFrame (littleEndian)
open WhirConcreteV13Encoding (slot salt)

example (i : Fin n) (s : WhirDynamicScript.Salt) (w : World) (msg : Input) (pos : ℕ) :
    let session := WhirConcreteV13Setup.split (fun _ : Fin n => s,w)
    let z := WhirDynamicSecurity.realize (slot fit) salt session.2
    ((z i).2 s).2 (.inl (msg,pos)) =
      w (.inl (1 :: (littleEndian 8 i.val ++ (littleEndian 32 s.val ++ (1 :: msg))),pos)) :=
  WhirConcreteV13Encoding.frame fit i s (WhirMultiDomains.tapes w).2 msg pos

example (W : ℕ) (hi : W ≤ 2^48) :
    experiment n (WhirConcreteV13Pooled.failure pads a fit attack W) ≤
      (W : ENNReal) / 2^128 :=
  WhirConcreteV13Pooled.security pads a fit attack W hi

example (W : ℕ) :
    experiment n (WhirConcreteV13Pooled.failure pads a fit attack W) ≤
      (W : ENNReal) / 2^128 :=
  WhirConcreteV13Pooled.work pads a fit attack W

example :
    experiment n (WhirConcreteV13Pooled.failure pads a fit attack (2^96)) ≤ 1 / 2^32 := by
  refine (WhirConcreteV13Pooled.full pads a fit attack _ (by decide)).trans (le_of_eq ?_)
  rw [Nat.cast_pow,Nat.cast_ofNat,ENNReal.div_eq_div_iff
    (by positivity) (by finiteness) (by positivity) (by finiteness),mul_one,← pow_add]

example (allPads : Fin (2^64) → Pads) (client : Trusted → Client (2^64)) :
    experiment (2^64) (WhirConcreteV13Pooled.failure allPads a le_rfl client (2^128-1)) ≤
      ((2^128-1 : ℕ) : ENNReal) / 2^128 :=
  WhirConcreteV13Pooled.full _ _ _ _ _ (by decide)

example (limit : Fin n → ℕ) (W : ℕ) (budget : WhirDynamicJoint.reserve limit ≤ W) :
    experiment n (WhirConcreteV13Security.failure pads a fit attack limit) ≤
      (W : ENNReal) / 2^128 :=
  WhirConcreteV13Security.security pads a fit attack limit W budget

end
end FormalProof4FHE.HasteBoots.ConcreteV13Audit
