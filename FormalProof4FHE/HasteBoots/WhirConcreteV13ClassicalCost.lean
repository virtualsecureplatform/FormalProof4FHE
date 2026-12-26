module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalMachine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalCost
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
open WhirHonestStreamPrice (cap)
open WhirPooledLedger (fee admission)
open WhirDynamicCharge (price)
variable {n : ℕ} {S : Type}

def charge : Receipt n → ℕ
  | .read .. | .register .. => 2
  | .submit _ _ _ k => 1 + k
  | _ => 0

def checks : Receipt n → ℕ
  | .submit _ _ _ k => k
  | _ => 0

def attempts : Receipt n → ℕ
  | .submit .. => 1
  | _ => 0

def octets : Receipt n → ℕ
  | .read _ _ len _ => len
  | _ => 0

def total (f : Receipt n → ℕ) (l : List (Receipt n)) := (l.map f).sum

abbrev work (l : List (Receipt n)) := total charge l

theorem add (f : Receipt n → ℕ) (a b : List (Receipt n)) :
    total f (a ++ b) = total f a + total f b := by simp [total]

theorem budget (l : List (Receipt n)) : work l ≤ 2*l.length + total checks l := by
  induction l with
  | nil => simp [work,total]
  | cons e l ih =>
    cases e <;> simp only [work,total,List.map_cons,List.sum_cons,List.length_cons,
      checks,charge] at * <;> omega

variable (t : Trusted) (pads : Fin n → Pads) (z : Realization n)
    (d : Registry n) (i : Fin n)

theorem limit (q : Request) : verification t z d i q ≤ cap := by
  unfold verification
  cases d i with
  | none => exact Nat.zero_le _
  | some p =>
    dsimp only
    split
    · exact WhirMultiFeedback.limit ..
    · exact Nat.zero_le _

theorem register (xy : Pair) :
    fee t config (z i) (d i) (encode (pads i) (.register xy)) ≤ 2 := by
  rcases d i with _|⟨j,s,p⟩ <;> simp [fee,price,admission,encode]

theorem submit (q : Request) :
    fee t config (z i) (d i) (encode (pads i) (.submit q)) = 1 + verification t z d i q := by
  unfold verification
  rcases d i with _|⟨j,s,p⟩ <;> simp [fee,price,admission,encode]
  split <;> omega

variable (u : World) (m : Machine n S)

theorem bounded (fuel : ℕ) (s : S) :
    let l := (run t pads z u m fuel s d).trace
    l.length ≤ fuel ∧ total checks l ≤ cap * total attempts l := by
  induction fuel generalizing d s with
  | zero => simp [run,stop,total]
  | succ k ih =>
    rw [run]
    cases m s with
    | halt => simp [stop,total]
    | localStep next =>
      simpa [record,total,attempts,checks] using ih d next
    | publicKey next =>
      simpa [record,total,attempts,checks] using ih d (next t)
    | read x off len next =>
      simpa [record,total,attempts,checks] using ih d (next (bytes u x off len))
    | register i xy next =>
      let r := reply t pads z d i (.register xy)
      simpa [record,total,attempts,checks,r] using
        ih (update pads d i (.register xy) r) (next r)
    | submit i q next =>
      let r := reply t pads z d i (.submit q)
      obtain ⟨a,b⟩ := ih (update pads d i (.submit q) r) (next r)
      simp only [record,total,List.length_cons,List.map_cons,List.sum_cons,checks,attempts,
        Nat.mul_add,Nat.mul_one]
      exact ⟨Nat.succ_le_succ a,Nat.add_le_add (limit t z d i q) b⟩

theorem phases (pre live : ℕ) (s : S) :
    let a := run t pads z u m pre s d
    let b := run t pads z u m live a.state a.registry
    work (run t pads z u m (pre+live) s d).trace = work a.trace + work b.trace := by
  rw [resume]
  exact add _ _ _

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalCost
