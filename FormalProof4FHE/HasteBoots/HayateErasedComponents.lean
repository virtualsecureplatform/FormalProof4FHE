module
public import FormalProof4FHE.HasteBoots.HayateErasure

@[expose] public section
/-!
# Packed challenges and component outputs are independent of the pool
-/
namespace FormalProof4FHE.HasteBoots.HayateErasedComponents

open HayateAtomic (V rare)
open HayatePacked (Shape Rows)
open HayateCubic (Pool)
open HayateEquality (Track Tables)
open HayateBundles (Tuple)
open HayateComponent (Component)
open HayateRepresentable (mapped)
open HayateErasure (Same map bind sequence)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

variable {I Y J T A B : Type} {r d k n t g : ℕ} {bs xs ys : List Bool} (p q : Pool I)

theorem atomic [Fintype Y] {e : HayateCoins.Vector k ≃ Y} {b c : I → Y → Prop}
    {size : k ≤ 548} {hp : ∀ i ∈ p.list, rare (b i)} {hq : ∀ i ∈ q.list, rare (c i)} :
    Same (HayateAtomic.play p e b size hp) (HayateAtomic.play q e c size hq) := by
  intro l
  rw [HayateAtomic.play,HayateAtomic.play,mapped,mapped]
  exact congrArg (fun z => e (HayateCoins.vector k z))
    ((HayateDraws.narrow (HayateAtomic.test p e b size hp)
      (HayateAtomic.price p e b size hp) l).trans
    (HayateDraws.narrow (HayateAtomic.test q e c size hq)
      (HayateAtomic.price q e c size hq) l).symm)

theorem packed [Fintype T] (s : Shape J T) (n : ℕ) (m : s.Messages n) (a : I → Rows J n)
    (start : V) : Same (s.play p n m a start) (s.play q n m a start) := by
  induction n generalizing start with
  | zero => exact fun _ => rfl
  | succ n ih =>
    rw [Shape.play,Shape.play]
    apply HayateErasure.bind
    · exact atomic p q
    exact fun _ => map (ih _ _ _)

theorem zero [Fintype T] {s : Shape J T} (u : HayateZero.Proof s n)
    (a : I → Rows J (n+1)) : Same (u.play p a) (u.play q a) := by
  unfold HayateZero.Proof.play
  apply HayateErasure.bind
  · exact atomic p q
  intro x
  apply HayateErasure.bind
  · exact atomic p q
  exact fun _ => map (packed p q _ _ _ _ _)

theorem equality (n : ℕ) (u : J → Track n) (a : I → Tables u) :
    Same (HayateEquality.play p n u a) (HayateEquality.play q n u a) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    rw [HayateEquality.play,HayateEquality.play]
    apply HayateErasure.bind
    · exact atomic p q
    exact fun _ => map (ih _ _)

variable (a b : Pool (Tuple r))

theorem products (u : HayateProducts.Proof r d n t g) : Same (u.play a) (u.play b) := by
  unfold HayateProducts.Proof.play
  apply HayateErasure.bind
  · intro l
    rw [HayateShared.Family.play,HayateShared.Family.play,mapped,mapped,
      HayateDraws.wide,HayateDraws.wide]
  exact fun _ => map (sequence _ (fun _ => zero a b _ _))

variable {a b}

theorem pair {x : Component a d bs A xs} {y : Component b d bs A xs}
    {f : A → Component a d bs B ys} {g : A → Component b d bs B ys}
    (one : Same x.play y.play) (two : ∀ z, Same (f z).play (g z).play) :
    Same (x.thenDo f).play (y.thenDo g).play :=
  bind one fun z => map (two z)

theorem array {f : Fin n → Component a d bs A xs} {g : Fin n → Component b d bs A xs}
    (each : ∀ i, Same (f i).play (g i).play) :
    Same (Component.array f).play (Component.array g).play :=
  sequence n each

end
end FormalProof4FHE.HasteBoots.HayateErasedComponents
