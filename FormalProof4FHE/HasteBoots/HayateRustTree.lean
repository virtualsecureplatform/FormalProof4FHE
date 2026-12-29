module
public import FormalProof4FHE.HasteBoots.HayatePointTape

@[expose] public section
/-!
# Reading the multiplicative GKR checks from a scalar tape

A successful path consists of a top product comparison and a sequence
of checked layers. The chronological challenges determine the exact
output of the security script for every source pool.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustTree

open HayateGoldSix (K)
open HayateCubic (Pool Point)
open HayateProductLayer (Proof Level Pairs Claims Coins products mix)
open HayateProductTree (calls)
open HayateQuantumFold (scalar)
open HayateProfiles (Tape)
open HayateRepresentable (serial mapped)
open HayatePointTape (draw ask coordinates)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {I : Type} {j k n : Nat} {l : List Tape} {ks tail : List K}
    {path : HayateProductTree.Path (j+1) n} {r : Point k} {v goal : Claims (j+1)}
    {s : Proof (j+1) k} {c : Coins k}

def values (c : Coins k) := c.alpha :: (List.ofFn c.rho ++ [c.mu])
def entries (cs : HayateGrand.Coins j) :=
  (List.ofFn cs).flatMap fun a => [a.1,a.2]

theorem listed (cs : HayateGrand.Coins j) : (entries cs).length = 2*j := by
  induction j with
  | zero => simp [entries]
  | succ j ih =>
    unfold entries at *
    rw [List.ofFn_succ,List.flatMap_cons,List.length_append]
    change 2 + ((List.ofFn (Fin.tail cs)).flatMap _).length = _
    rw [ih]
    omega

theorem vector (v : Point k) (sent : l.map scalar = List.ofFn v ++ tail) :
    coordinates k l = v := by
  induction k generalizing l with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    rw [List.ofFn_succ] at sent
    cases l with
    | nil => contradiction
    | cons a l =>
      obtain ⟨x,xs⟩ := List.cons.inj sent
      rw [coordinates,List.headD_cons,List.tail_cons,x,ih _ xs]
      exact Fin.cons_self_tail v

theorem layer (p : Pool I) (jobs : j ≤ 2^53) (rows : I → Level (j+1))
    (sent : l.map scalar = values c ++ tail) :
    (Proof.play p s r v rows jobs).run l = c := by
  erw [Proof.play,serial,serial,mapped,ask,draw,ask,List.length_replicate]
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain ⟨first,rest⟩ := List.cons.inj sent
    change l.map scalar = (List.ofFn c.rho ++ [c.mu]) ++ tail at rest
    rw [List.append_assoc] at rest
    have rc := vector c.rho rest
    have last := congrArg (List.drop k) rest
    rw [← List.map_drop,List.drop_left' List.length_ofFn] at last
    have end' : scalar ((l.drop k).headD 0) = c.mu := by
      cases eq : l.drop k with
      | nil => rw [eq] at last; contradiction
      | cons x xs => rw [eq] at last;exact (List.cons.inj last).1
    change HayateProductLayer.Coins.mk (scalar a) (coordinates k l) (scalar ((l.drop k).headD 0)) = c
    rw [first,rc,end']
structure Agrees (goal : Claims (j+1)) (path : HayateProductTree.Path (j+1) n)
    (pt : Point (n+1)) (v : Claims (j+1)) (ks : List K) : Prop where
  cost : ks.length = (calls n).length
  run : ∀ {I : Type} (p : Pool I) (jobs : j ≤ 2^53) (rows : I → Level (j+1))
    {l : List Tape} {more : List K}, l.map scalar = ks ++ more →
    let out := (HayateProductTree.play p jobs goal path rows).run l
    out.ok ∧ out.point = pt ∧ out.values = v

variable {pt : Point (n+1)} {ev : Pairs (j+1)}

theorem top (m : K) (eq : products ev = goal) :
    Agrees goal (.top ev) (Fin.cons m Fin.elim0) (mix ev m) [m] := by
  refine ⟨rfl,?_⟩
  intro I p jobs rows l more sent
  cases l with
  | nil => contradiction
  | cons a l =>
    have he : scalar a = m := (List.cons.inj sent).1
    dsimp only
    erw [HayateProductTree.play,mapped,ask,List.headD_cons,he]
    exact ⟨eq,rfl,rfl⟩

theorem Agrees.step (old : Agrees goal path pt v ks)
    {layerMsg : Proof (j+1) (n+1)} {coins : Coins (n+1)}
    (checked : layerMsg.verify pt v coins) :
    Agrees goal (.step path layerMsg) coins.point (mix layerMsg.child coins.mu)
      (ks ++ values coins) := by
  refine ⟨by simp only [calls,values,HayateProductLayer.budget,List.length_append,
    List.length_cons,List.length_nil,List.length_ofFn,List.length_replicate,old.cost];omega,?_⟩
  intro I p jobs rows l more sent
  rw [List.append_assoc] at sent
  have here := old.run p jobs (fun i => HayateProductLayer.parent (rows i)) sent
  dsimp only at here ⊢
  erw [HayateProductTree.play,serial,mapped]
  rw [here.2.1,here.2.2]
  have read : (l.drop (calls n).length).map scalar = values coins ++ more := by
    rw [List.map_drop,sent,List.drop_left' old.cost]
  rw [layer p jobs rows read]
  exact ⟨⟨here.1,checked⟩,rfl,rfl⟩

theorem tickets {p : Pool I} {h : n ≤ 31} (tasks : Fin j → HayateGrand.Job I n)
    (cs : HayateGrand.Coins j) (sent : l.map scalar = entries cs ++ tail) :
    (HayateGrand.draw p h j tasks).run l = cs := by
  induction j generalizing l with
  | zero => exact Subsingleton.elim _ _
  | succ j ih =>
    unfold entries at sent
    rw [List.ofFn_succ,List.flatMap_cons,List.append_assoc] at sent
    cases l with
    | nil => contradiction
    | cons a l =>
      cases l with
      | nil => simp at sent
      | cons b l =>
        obtain ⟨ea,more⟩ := List.cons.inj sent
        obtain ⟨eb,rest⟩ := List.cons.inj more
        erw [HayateGrand.draw,serial,mapped,HayateGrand.Job.play,serial,mapped,ask]
        change Fin.cons (scalar a, scalar b)
          ((HayateGrand.draw p h j (Fin.tail tasks)).run l) = cs
        rw [ea,eb,ih (Fin.tail tasks) (Fin.tail cs) rest]
        exact Fin.cons_self_tail cs
theorem data {p : Pool I} {a : HayateGkr.Data I j n} {cs : HayateGrand.Coins (j+1)}
    (hist : Agrees (HayateGrand.target a.tasks cs) a.path pt v ks)
    (sent : l.map scalar = (entries cs ++ ks) ++ tail) :
    let out := (a.play p).run l
    out.coins = cs ∧ out.tree.ok ∧ out.tree.point = pt ∧ out.tree.values = v := by
  rw [List.append_assoc] at sent
  have read : (l.drop (2*(j+1))).map scalar = ks ++ tail := by
    rw [List.map_drop,sent,List.drop_left' (listed _)]
  dsimp only
  erw [HayateGkr.Data.play,serial,mapped,List.length_replicate,tickets a.tasks cs sent]
  exact ⟨rfl,hist.run p _ (HayateGrand.leaves a.tasks cs) read⟩
end
end FormalProof4FHE.HasteBoots.HayateRustTree
