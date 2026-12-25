module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSentEvent

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuth
open WhirHonestSiblings (Shape paired parents smaller)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirNativeFractionPath (visits)
open WhirMultiProof (Entry Group group node)
open WhirProofProgram (tree level)
open WhirSharedMachine (shared)
open InputIndexedOracle (World sha512)
open NativeRootMessage (Digest)
open WhirForkExecution (next)
noncomputable section

theorem order {xs : List Entry} {aux rest : List Digest} {gs : List Group}
    (ok : group xs aux = some (gs,rest)) :
    gs.map Prod.fst = parents (xs.map Prod.fst) := by
  induction xs,aux using group.induct generalizing gs rest with
  | case1 => cases Option.some.inj ok; rfl
  | case2 => cases ok
  | case3 x s ss => cases Option.some.inj ok; rfl
  | case4 x y xs aux pair ih =>
    rw [group.eq_def] at ok
    simp only [ite_eq_left pair] at ok
    obtain ⟨⟨g,a⟩,done,e⟩ := Option.map_eq_some_iff.mp ok
    cases e
    simp only [List.map_cons,parents.eq_3,ite_eq_left (show paired x.1 y.1 from pair),ih done]
  | case5 x y xs miss => simp [group,miss] at ok
  | case6 x y xs miss s ss ih =>
    rw [group,ite_eq_right miss] at ok
    obtain ⟨⟨g,a⟩,done,e⟩ := Option.map_eq_some_iff.mp ok
    cases e
    have tail := ih done
    rw [List.map_cons] at tail
    simp only [List.map_cons,parents.eq_3,ite_eq_right (show ¬ paired x.1 y.1 from miss),
      WhirMultiProof.single,tail]

variable (w : World) (rt : Digest) (d h : ℕ) (xs : List Entry) (zs : List Digest)
def compute (g : Group) : Entry := (g.1,sha512 (shared w) (node h g.1 g.2))

theorem hashed (gs : List Group) :
    value (level h gs) w = some (gs.map (compute w h)) ∧ cost (level h gs) w = gs.length := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    obtain ⟨p,q⟩ := g
    have first : value (WhirProofProgram.hash (node h p q)) w = some (sha512 (shared w) (node h p q)) := rfl
    have size : cost (WhirProofProgram.hash (node h p q)) w = 1 := rfl
    rw [level]
    unfold WhirForkExecution.next
    simp only [result,charge,first,size,ih.1,ih.2]
    exact ⟨rfl,by change 1 + (gs.length + 0) = gs.length + 1; omega⟩

theorem leavesAtRoot :
    ((value (tree rt 0 h xs zs) w).isSome = true ↔ zs = [] ∧ xs = [(0,rt)]) ∧
      cost (tree rt 0 h xs zs) w = 0 := by
  rw [tree]
  unfold WhirProofProgram.ensure
  split
  · rename_i pass
    exact ⟨iff_of_true rfl pass,rfl⟩
  · rename_i fail
    exact ⟨iff_of_false (by intro bad; cases bad) fail,rfl⟩

theorem incomplete (bad : group xs zs = none) :
    (value (tree rt (d+1) h xs zs) w).isSome = false ∧
      cost (tree rt (d+1) h xs zs) w = 0 := by
  rw [tree,bad]
  exact ⟨rfl,rfl⟩

theorem recurse {gs : List Group} {rest : List Digest} (pass : group xs zs = some (gs,rest)) :
    let bs := gs.map (compute w (h+1))
    value (tree rt (d+1) h xs zs) w = value (tree rt d (h+1) bs rest) w ∧
      cost (tree rt (d+1) h xs zs) w = gs.length + cost (tree rt d (h+1) bs rest) w := by
  dsimp only
  rw [tree,pass]
  unfold WhirForkExecution.next
  obtain ⟨v,c⟩ := hashed w (h+1) gs
  simp only [result,charge,v,c,and_self]

theorem nextPositions {gs : List Group} {rest : List Digest} (pass : group xs zs = some (gs,rest)) :
    (gs.map (compute w h)).map Prod.fst = parents (xs.map Prod.fst) :=
  (List.map_map ..).trans (order pass)

theorem measured :
    cost (tree rt d h xs zs) w ≤ visits d (xs.map Prod.fst) ∧
    ((value (tree rt d h xs zs) w).isSome = true →
     cost (tree rt d h xs zs) w = visits d (xs.map Prod.fst)) := by
  induction d generalizing h xs zs with
  | zero =>
    have eq := (leavesAtRoot w rt h xs zs).2
    exact ⟨le_of_eq eq,fun _ => eq⟩
  | succ d ih =>
    rw [visits]
    cases step : group xs zs with
    | none =>
      obtain ⟨v,c⟩ := incomplete w rt d h xs zs step
      rw [v,c]
      exact ⟨Nat.zero_le _,fun e => by cases e⟩
    | some pair =>
      obtain ⟨gs,rest⟩ := pair
      obtain ⟨v,c⟩ := recurse w rt d h xs zs step
      have path := ih (h+1) (gs.map (compute w (h+1))) rest
      rw [nextPositions w (h+1) xs zs step] at path
      have count := congrArg List.length (order step)
      rw [List.length_map] at count
      rw [c,v,count]
      exact ⟨Nat.add_le_add_left path.1 _,fun ok => congrArg (Nat.add _) (path.2 ok)⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuth
