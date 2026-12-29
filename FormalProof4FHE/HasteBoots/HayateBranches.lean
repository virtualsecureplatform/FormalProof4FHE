module
public import FormalProof4FHE.HasteBoots.HayateDelivered

@[expose] public section
/-!
# The announced part of a product-tree path

Within each layer the batching draw comes first. The next k
draws each see one new cubic message. The pair of child claims
is supplied only before the final interpolation draw.
-/
namespace FormalProof4FHE.HasteBoots.HayateBranches

open HayateGuide (Guide)
open HayateCubic (Pool)
open HayateProfiles (Tape)
open HayateScript (Script)
open HayateProductTree (calls)
open HayateProductLayer (Proof Level Claims)
open HayateCubicPrefix (Start layer)
open HayateGkrPrefix (Tree left right body run tree guide)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000

variable {I : Type} {j k n : ℕ}

def sent (u : Proof j k) (i : ℕ) : Proof j k :=
  ⟨fun x => if x.val < i then u.msg x else 0,if k < i then u.child else 0⟩

theorem all_sent (u : Proof j k) {i : ℕ} (ready : k < i) : sent u i = u := by
  have eq : (fun x : Fin k => if x.val < i then u.msg x else 0) = u.msg := by
    funext x
    rw [ite_eq_left (x.isLt.trans ready)]
  rw [sent,eq,ite_eq_left ready]

def visible : {n : ℕ} → HayateProductTree.Path j n → ℕ → HayateProductTree.Path j n
  | 0,.top child,_ => .top child
  | n+1,.step p u,i => .step (visible p i) (sent u (i - (calls n).length))

theorem full (p : HayateProductTree.Path j n) {i : ℕ} (ready : (calls n).length ≤ i) :
    visible p i = p := by
  induction p with
  | top => rfl
  | @step n p u ih =>
    simp only [calls,List.length_append,HayateProductLayer.budget,
      List.length_cons,List.length_nil,List.length_replicate] at ready
    rw [visible,ih (by omega),all_sent _ (by omega)]

variable (jobs : j ≤ 2^53)

theorem kept (z : Start I j k) (u v : Proof (j+1) k) (l : List Tape)
    (eq : sent u l.length = sent v l.length) :
    (layer jobs).view (z,u) l = (layer jobs).view (z,v) l := by
  unfold layer
  apply HayateDelivered.bind
  · exact fun _ => rfl
  intro pos
  have one : [false].length = 1 := rfl
  apply HayateDelivered.bind
  · intro _
    have h := congrArg Proof.msg eq
    have e : (fun x : Fin k => if x.val ≤ (l.drop [false].length).length then u.msg x else 0) =
        (fun x => if x.val ≤ (l.drop [false].length).length then v.msg x else 0) := by
      funext x
      have hi : x.val ≤ (l.drop [false].length).length ↔ x.val < l.length := by
        rw [List.length_drop]; omega
      simp only [hi]
      exact congrFun h x
    simp only [Guide.pull,HayateCubicPrefix.suffix,e]
  intro hi
  rw [List.length_replicate,List.length_drop] at hi
  rw [all_sent u (by omega),all_sent v (by omega)] at eq
  rw [eq]

theorem transfer {P A : Type} {bs : List Bool} {f g : P → Script A bs}
    (eq : f = g) (v : Guide g) (p q : P) (l : List Tape)
    (h : v.view p l = v.view q l) :
    (Eq.mpr (congrArg Guide eq) v).view p l = (Eq.mpr (congrArg Guide eq) v).view q l := by
  subst f
  exact h

theorem levels (p : Pool I) (target : Claims (j+1)) (rows : I → Level (j+1))
    (x y : HayateProductTree.Path (j+1) n) (l : List Tape)
    (eq : visible x l.length = visible y l.length) :
    (tree jobs n).view ⟨p,target,x,rows⟩ l =
      (tree jobs n).view ⟨p,target,y,rows⟩ l := by
  induction n generalizing rows l with
  | zero =>
    cases x
    cases y
    rw [visible,visible] at eq
    rw [eq]
  | succ n ih =>
    cases x with | step x a =>
    cases y with | step y b =>
    rw [visible,visible] at eq
    obtain ⟨same,h⟩ := HayateProductTree.Path.step.inj eq
    rw [tree]
    apply transfer (HayateGkrPrefix.split jobs)
    apply HayateDelivered.bind
    · exact fun _ => ih _ _ _ _ same
    intro ready
    rw [full x ready,full y ready] at same
    subst y
    simp only [Guide.pull,Guide.map,left,right,HayateGkrPrefix.prev,HayateGkrPrefix.last]
    apply kept
    rw [List.length_drop]
    exact h

def announced (u : HayateGkr.Data I j n) (i : ℕ) :=
  (u.tasks,if 2*(j+1) ≤ i then some (visible u.path (i-2*(j+1))) else none)

theorem agreed (width : j+1 ≤ 18) (height : n+1 ≤ 31)
    (p : Pool I) (u v : HayateGkr.Data I j n) (l : List Tape)
    (eq : announced u l.length = announced v l.length) :
    (guide width height).view (p,u) l = (guide width height).view (p,v) l := by
  obtain ⟨tasks,h⟩ := Prod.mk.inj eq
  unfold guide
  apply HayateDelivered.bind
  · exact fun _ => congrArg (Prod.mk p) tasks
  intro ready
  rw [List.length_replicate] at ready
  rw [ite_eq_left ready,ite_eq_left ready] at h
  simp only [Guide.pull,Guide.map,tasks]
  apply levels
  rw [List.length_drop,List.length_replicate]
  exact Option.some.inj h

end
end FormalProof4FHE.HasteBoots.HayateBranches
