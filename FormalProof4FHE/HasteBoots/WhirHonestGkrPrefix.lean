module
public import FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage

@[expose] public section
/-! Dependency of a GKR layer on the preceding point and the coordinates
already drawn. A later layer cannot change an earlier message. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix
open WhirGoldFour (K)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain Index point)
open WhirGateCubic (Vec)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags write leaves)
open WhirGkrRewind (tree oracle)
open WhirHonestLayerMessages (message Cubic)
noncomputable section

variable {s : Setup} {n m r : ℕ} (c d : Chain s n m)

structure Prefix (k : ℕ) : Prop where
  stage : c.stage = d.stage
  mu : c.mu = d.mu
  zk : c.zk = d.zk
  layers : ∀ i : Index s, i.val < k → c.layers i = d.layers i

variable {c d} {e : Chain s n m} {k l : ℕ}

theorem refl (c : Chain s n m) (k : ℕ) : Prefix c c k :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

theorem trans (h : Prefix c d k) (g : Prefix d e k) : Prefix c e k :=
  ⟨h.stage.trans g.stage,h.mu.trans g.mu,h.zk.trans g.zk,
    fun i hi => (h.layers i hi).trans (g.layers i hi)⟩

theorem shorten (h : Prefix c d k) (le : l ≤ k) : Prefix c d l :=
  ⟨h.stage,h.mu,h.zk,fun i hi => h.layers i (hi.trans_le le)⟩

variable (a : Memory) (x : Plan s r) (f : Flags s) (j : Index s)

theorem previous (h : Prefix c d j.val) : point c j = point d j := by
  rcases j with ⟨_|k,hk⟩
  · exact congrArg (fun v => fun _ : Fin 1 => v) h.mu
  · have eq := h.layers ⟨k,by omega⟩ (by simp)
    simp only [point,eq]

def level (b : Chain s n m) := tree (leaves b x) (j.val+1) j.isLt

theorem same_level (h : Prefix c d j.val) : level x j c = level x j d := by
  unfold level leaves
  rw [h.stage]

theorem same_oracle (h : Prefix c d j.val)
    (alpha : (c.layers j).alpha = (d.layers j).alpha) :
    oracle c j a (level x j c) = oracle d j a (level x j d) := by
  funext y
  simp only [oracle,previous j h,same_level x j h,WhirGkrRewind.actual,
    WhirGkrLayer.weightP,WhirGkrLayer.weightQ,alpha,h.zk]

private theorem congr_message {k : ℕ} {g g' : Vec k → K} {z z' : Vec k}
    (eq : g = g') (h : Cubic g z) (h' : Cubic g' z') (i : Fin k)
    (prior : ∀ l < i, z l = z' l) : message g z h i = message g' z' h' i := by
  subst g'
  exact WhirHonestLayerMessages.causal g z z' h h' i prior

theorem poly (h : Prefix c d j.val) (alpha : (c.layers j).alpha = (d.layers j).alpha)
    (i : Fin (j.val+1)) (prior : ∀ l < i, (c.layers j).rho l = (d.layers j).rho l) :
    ((write c a x f).layers j).poly i = ((write d a x f).layers j).poly i :=
  congr_message (same_oracle a x j h alpha) (WhirHonestLayerMessages.degree c j a (level x j c))
    (WhirHonestLayerMessages.degree d j a (level x j d)) i prior

theorem children (h : Prefix c d j.val) (rho : (c.layers j).rho = (d.layers j).rho) :
    ((write c a x f).layers j).children = ((write d a x f).layers j).children := by
  change WhirHonestLevels.children c j a (level x j c) (f.children j) =
    WhirHonestLevels.children d j a (level x j d) (f.children j)
  funext i u
  simp only [WhirHonestLevels.children,same_level x j h,rho]

theorem layer (h : Prefix c d (j.val+1)) :
    (write c a x f).layers j = (write d a x f).layers j := by
  have prev := shorten h (Nat.le_succ _)
  have eq := h.layers j (Nat.lt_succ_self _)
  have polys := funext (fun i => poly a x f j prev (by rw [eq]) i (by rw [eq]; intros; rfl))
  have kids := children a x f j prev (by rw [eq])
  have first := congrArg WhirGkrLayout.Layer.alpha eq
  have mid := congrArg WhirGkrLayout.Layer.rho eq
  have last := congrArg WhirGkrLayout.Layer.mu eq
  exact (show ∀ v u : WhirGkrLayout.Layer s (j.val+1),
    v.alpha = u.alpha → v.poly = u.poly → v.rho = u.rho → v.children = u.children →
    v.mu = u.mu → v = u from by rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩; simp; exact fun a b c d e => ⟨a,b,c,d,e⟩)
    _ _ first polys mid kids last

end
end FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix
