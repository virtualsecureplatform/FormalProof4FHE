module
public import FormalProof4FHE.HasteBoots.HayateDraws

@[expose] public section
/-!
# Replay after changing the candidate list

The list is used to define exceptional events, never to produce a
verifier message. Equality of outputs is proved for arbitrary tapes,
including all partial runs used to interpret the next request.
-/
namespace FormalProof4FHE.HasteBoots.HayateErasure

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateScript (Script)
open HayateCubic (Pool Bank Msgs Point)
open HayateProductLayer (Level Claims)
open HayateGrand (Job)
open HayateRepresentable (serial mapped)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

variable {A B I : Type} {bs cs : List Bool} {k j n : ℕ}

def Same (x y : Script A bs) := ∀ l, x.run l = y.run l

theorem map {x y : Script A bs} {f : A → B} (h : Same x y) :
    Same (x.map f) (y.map f) := by
  intro l
  rw [mapped,mapped,h]

theorem bind {x y : Script A bs} {f g : A → Script B cs} (h : Same x y)
    (e : ∀ z, Same (f z) (g z)) : Same (x.bind f) (y.bind g) := by
  intro l
  rw [serial,serial,h,e]

theorem sequence (n : ℕ) {f g : Fin n → Script A bs} (e : ∀ i, Same (f i) (g i)) :
    Same (HayateCollect.sequence n f) (HayateCollect.sequence n g) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    rw [HayateCollect.sequence,HayateCollect.sequence]
    exact bind (e 0) fun _ => map (ih (fun i => e i.succ))

variable (p q : Pool I)

theorem ask {b c : I → K → Prop}
    {hp : ∀ i ∈ p.list, (Finset.univ.filter (b i)).card ≤ 2^53}
    {hq : ∀ i ∈ q.list, (Finset.univ.filter (c i)).card ≤ 2^53} :
    Same (p.ask b hp) (q.ask c hq) := by
  intro l
  rw [Pool.ask,Pool.ask,mapped,mapped,HayateDraws.small,HayateDraws.small]

theorem small {b c : K → Prop} {hp : (Finset.univ.filter b).card ≤ 2^88}
    {hq : (Finset.univ.filter c).card ≤ 2^88} :
    Same (Script.small b hp) (Script.small c hq) := by
  intro l
  rw [HayateDraws.small,HayateDraws.small]

theorem cubic (k : ℕ) (m : Msgs k) (s : I → Bank j) :
    Same (HayateCubic.draw p k m s) (HayateCubic.draw q k m s) := by
  induction k generalizing s with
  | zero => exact fun _ => rfl
  | succ k ih =>
    rw [HayateCubic.draw,HayateCubic.draw]
    apply bind
    · exact ask p q
    exact fun _ => map (ih _ _)

theorem layer (s : HayateProductLayer.Proof (j+1) k) (r : Point k) (cur : Claims (j+1))
    (v : I → Level (j+1)) (jobs : j ≤ 2^53) :
    Same (s.play p r cur v jobs) (s.play q r cur v jobs) := by
  unfold HayateProductLayer.Proof.play
  apply bind
  · exact ask p q
  exact fun _ => bind (cubic p q _ _ _) (fun _ => map (ask p q))

theorem tree (jobs : j ≤ 2^53) (target : Claims (j+1)) (path : HayateProductTree.Path (j+1) n)
    (v : I → Level (j+1)) :
    Same (HayateProductTree.play p jobs target path v)
      (HayateProductTree.play q jobs target path v) := by
  induction path generalizing v with
  | top =>
    rw [HayateProductTree.play,HayateProductTree.play]
    exact map (ask p q)
  | step path s ih =>
    rw [HayateProductTree.play,HayateProductTree.play]
    exact bind (ih _) fun _ => map (layer p q _ _ _ _ _)

theorem lookup (fits : n ≤ 31) (j : ℕ) (u : Fin j → Job I n) :
    Same (HayateGrand.draw p fits j u) (HayateGrand.draw q fits j u) := by
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    rw [HayateGrand.draw,HayateGrand.draw]
    apply bind
    · unfold Job.play
      exact bind (ask p q) (fun _ => map small)
    exact fun _ => map (ih _)

theorem gkr (s : HayateGkr.Data I j n) : Same (s.play p) (s.play q) := by
  unfold HayateGkr.Data.play
  exact bind (lookup _ _ _ _ _) fun _ => map (tree _ _ _ _ _ _)

end
end FormalProof4FHE.HasteBoots.HayateErasure
