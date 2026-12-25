module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuthMeter

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuthLimit
open WhirHonestSiblings (Shape)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirNativeFractionAuth (compute measured recurse hashed)
open WhirNativeFractionAuthLeaves (entryAt leafProgram encoded entries)
open WhirNativeFractionPath (visits visitBound sizes)
open WhirNativeFractionRootMeter (meter bind_meter pure_meter)
open WhirMultiProof (Entry Group group node node_length)
open WhirProofProgram (hash leaves tree level verify ensure)
open WhirSharedMachine (shared)
open InputIndexedOracle (World Input sha512)
open NativeRootMessage (Digest)
open WhirForkExecution (Check next)
noncomputable section

variable (w : World) (f : ℕ → ℕ)

open WhirNativeFractionAuthMeter (leafWeight treeWeight)
open WhirNativeFractionAuthLeaves (verifyTree)
open OracleProgram (Program)

structure Bounded (p : Check Unit) (n : ℕ) : Prop where
  upper : meter w f p ≤ n
  reached : (value p w).isSome = true → meter w f p = n

variable {w : World} {f : ℕ → ℕ} {p q : Check Unit} {n m : ℕ}

theorem Bounded.guarded (h : Bounded w f p n) (g : Prop) [Decidable g] :
    Bounded w f (ensure g p) n := by
  unfold ensure
  split
  · exact h
  · exact ⟨Nat.zero_le _,fun impossible => by cases impossible⟩

theorem Bounded.link (a : Bounded w f p n) (b : Bounded w f q m) :
    Bounded w f (next p (fun _ => q)) (n+m) := by
  unfold WhirForkExecution.next
  constructor
  · rw [bind_meter]
    cases value p w with
    | none => exact Nat.add_le_add a.upper (Nat.zero_le _)
    | some => exact Nat.add_le_add a.upper b.upper
  · rw [bind_meter,result]
    cases h : value p w with
    | none => intro impossible; cases impossible
    | some =>
      intro pass
      exact congrArg₂ Nat.add (a.reached (by rw [h];rfl)) (b.reached pass)

variable (w : World) (f : ℕ → ℕ)
    {A : Type} (enc : ℕ → A → Input) (get : ℕ → A) (len : ℕ)
    (size : ∀ i, (enc i (get i)).length = len) (js : List ℕ)
    (rt : Digest) (d : ℕ) (zs : List Digest)

def limit := js.length * f len + visits d js * f 134

include size in
theorem path (shape : Shape d js) :
    Bounded w f (verify enc get rt d js zs) (limit f len js d) := by
  let msg := fun i => enc i (get i)
  let leaves' := js.map (entryAt w msg)
  let top := tree rt d 0 leaves' zs
  have meterEq : meter w f (verify enc get rt d js zs) =
      js.length * f len + cost top w * f 134 := by
    have test : d ≤ 32 ∧ js ≠ [] ∧ js.length =
        (js.map fun i => sha512 (shared w) (enc i (get i))).length ∧
        js.Pairwise (· < ·) ∧ ∀ i ∈ js, i < 2^d :=
      ⟨shape.1,shape.2.1,by rw [List.length_map],shape.2.2⟩
    rw [verify,WhirForkExecution.next,bind_meter,leafWeight w f enc get len size,
      (leafProgram w enc get js).1]
    simp only [ensure,ite_eq_left test,encoded w js (fun i => enc i (get i)),treeWeight]
    rfl
  have same := (verifyTree w enc get rt d js zs shape).1
  have bound := measured w rt d 0 leaves' zs
  have order : leaves'.map Prod.fst = js := entries w js msg
  rw [order] at bound
  constructor
  · rw [meterEq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ bound.1) _
  · intro ok
    rw [meterEq]
    rw [same] at ok
    exact congrArg (fun n => js.length * f len + n * f 134) (bound.2 ok)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuthLimit
