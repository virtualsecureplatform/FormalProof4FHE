module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalCompiler
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalCost

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalSimulation
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Reply Op)
open WhirDynamicGame (Entry Registry Realization decideReply advance)
open WhirConcreteV13Protocol (Pair Pads Command Client encode compile)
open WhirConcreteV13Profile (config)
open WhirHonestNativePublic (Trusted)
open WhirHonestStreamDesign (Request)
open WhirConcreteV13ClassicalDomain (Raw route session outside)
open scoped Classical
noncomputable section

open WhirConcreteV13ClassicalMachine
open WhirConcreteV13ClassicalCompiler
open WhirConcreteV13ClassicalCost (work charge total)
open WhirConcreteV13Pooled (safe)
open WhirPooledLedger (fee)

variable {n : ℕ} {S : Type} (fit : n ≤ 2^64) (t : Trusted) (pads : Fin n → Pads)

theorem next (z : Realization n) (d : Registry n) (W : ℕ) (i : Fin n) (a : Command)
    (f : Reply → Client n) (ok : safe t pads z (.step i a f) d W)
    (paid : fee t config (z i) (d i) (encode (pads i) a) ≤ W) :
    valid t pads z d i a ∧
      safe t pads z (f (reply t pads z d i a)) (update pads d i a (reply t pads z d i a))
        (W-fee t config (z i) (d i) (encode (pads i) a)) := ok paid

variable (x : Raw n) (v : World) (m : Machine n S)
local notation "Z" => session fit x
local notation "M" => simulate fit t (outside fit v (Prod.snd x)) m
local notation "R" => run t pads (session fit x) (Prod.snd x) m

private theorem remainder {a b W : ℕ} (le : a + b ≤ W) : b ≤ W - a := by omega

theorem sound (fuel : ℕ) (s : S) (d : Registry n) (W : ℕ)
    (paid : work (R fuel s d).trace ≤ W)
    (ok : safe t pads Z (M fuel s) d W) : ¬ (R fuel s d).bad := by
  induction fuel generalizing s d W with
  | zero => exact id
  | succ j ih =>
    rw [run] at paid ⊢
    rw [simulate] at ok
    cases h : m s with
    | halt => exact id
    | localStep k =>
      simp only [h,record,work,total,List.map_cons,List.sum_cons,charge,zero_add] at paid
      simp only [h] at ok
      exact not_or.mpr ⟨not_not.mpr trivial,ih k d W paid ok⟩
    | publicKey k =>
      simp only [h,record,work,total,List.map_cons,List.sum_cons,charge,zero_add] at paid
      simp only [h] at ok
      exact not_or.mpr ⟨not_not.mpr trivial,ih (k t) d W paid ok⟩
    | read msg off len k =>
      simp only [h,record,work,total,List.map_cons,List.sum_cons,charge] at paid
      refine not_or.mpr ⟨not_not.mpr trivial,?_⟩
      cases r : route fit msg with
      | none =>
        simp only [h,r,WhirConcreteV13ClassicalDomain.external fit v (Prod.snd x) msg off len r] at ok
        exact ih _ d W ((Nat.le_add_left _ _).trans paid) ok
      | some a =>
        simp only [h,r] at ok
        have eq : fee t config (Z a.i) (d a.i) (encode (pads a.i) (query a off len)) = 2 := by
          cases d a.i <;> rfl
        have tail := (next t pads Z d W _ _ _ ok (by rw [eq]; exact (Nat.le_add_right _ _).trans paid)).2
        rw [eq,readReply fit t pads x d msg off len a r,unchanged] at tail
        exact ih _ d (W-2) (remainder paid) tail
    | register i xy k =>
      simp only [h,record,work,total,List.map_cons,List.sum_cons,charge] at paid
      simp only [h] at ok
      have feeLe := WhirConcreteV13ClassicalCost.register t pads Z d i xy
      obtain ⟨yes,tail⟩ := next t pads Z d W _ _ _ ok (feeLe.trans ((Nat.le_add_right _ _).trans paid))
      refine not_or.mpr ⟨not_not.mpr yes,ih _ _ _ ?_ tail⟩
      exact remainder ((Nat.add_le_add_right feeLe _).trans paid)
    | submit i q k =>
      simp only [h,record,work,total,List.map_cons,List.sum_cons,charge] at paid
      simp only [h] at ok
      have eq := WhirConcreteV13ClassicalCost.submit t pads Z d i q
      obtain ⟨yes,tail⟩ := next t pads Z d W _ _ _ ok (by rw [eq];exact (Nat.le_add_right _ _).trans paid)
      rw [eq] at tail
      exact not_or.mpr ⟨not_not.mpr yes,ih _ _ _ (remainder paid) tail⟩

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalSimulation
