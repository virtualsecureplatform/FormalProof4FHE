module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuthPrice

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuthMeter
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

theorem hashWeight (s : Input) : meter w f (hash s) = f s.length := rfl

theorem levelWeight (h : ℕ) (gs : List Group) :
    meter w f (level h gs) = gs.length * f 134 := by
  induction gs with
  | nil => rw [level,pure_meter,List.length_nil,zero_mul]
  | cons g gs ih =>
    obtain ⟨p,q⟩ := g
    have first : value (hash (node h p q)) w = some (sha512 (shared w) (node h p q)) := rfl
    have previous := (hashed w h gs).1
    rw [level]
    unfold WhirForkExecution.next
    simp only [bind_meter,first,hashWeight,node_length,previous,ih,pure_meter,add_zero,List.length_cons,
      Nat.add_mul,one_mul,Nat.add_comm]

theorem treeWeight (rt : Digest) (d h : ℕ) (xs : List Entry) (zs : List Digest) :
    meter w f (tree rt d h xs zs) = cost (tree rt d h xs zs) w * f 134 := by
  induction d generalizing h xs zs with
  | zero => rw [tree]; unfold ensure; split <;> rw [pure_meter] <;> exact (zero_mul _).symm
  | succ d ih =>
    cases step : group xs zs with
    | none => rw [tree,step]; exact (zero_mul _).symm
    | some pair =>
      obtain ⟨gs,us⟩ := pair
      have c := (recurse w rt d h xs zs step).2
      rw [c,tree,step]
      have v := (hashed w (h+1) gs).1
      simp only [WhirForkExecution.next,bind_meter,v,levelWeight,ih,Nat.add_mul]

variable {A : Type} (enc : ℕ → A → Input) (get : ℕ → A) (len : ℕ)
    (size : ∀ i, (enc i (get i)).length = len) (js : List ℕ)

include size in
theorem leafWeight :
    meter w f (leaves enc get js) = js.length * f len := by
  induction js with
  | nil => rw [leaves,pure_meter,List.length_nil,zero_mul]
  | cons i js ih =>
    have first : value (hash (enc i (get i))) w = some (sha512 (shared w) (enc i (get i))) := rfl
    have previous := (leafProgram w enc get js).1
    rw [leaves]
    simp only [WhirForkExecution.next,bind_meter,first,hashWeight,size,previous,ih,pure_meter,add_zero,
      List.length_cons,Nat.add_mul,one_mul,Nat.add_comm]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuthMeter
