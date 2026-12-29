module
public import FormalProof4FHE.HasteBoots.HayateCubicPrefix

@[expose] public section
/-!
# Determining GKR requests in order from lookup data and layer messages

All jobs, including their multiplicities, are fixed before the tuple
hashes. The first layer has one low-bit draw. At every subsequent
layer the previous path is used first, then the current layer. No
prover messages for later layers occur in the current projection.
-/
namespace FormalProof4FHE.HasteBoots.HayateGkrPrefix

open HayateGuide (Guide)
open HayateCubicPrefix (Layer layer)
open HayateProductTree (Result play)
open HayateProductLayer (Level Claims Proof parent mix)
open HayateCubic (Pool)
open HayateGrand (Job Coins target leaves)
open HayateGkr (Data Output)
open HayateScript (Script)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

variable {I : Type} {j n : ℕ}

structure Tree (I : Type) (j n : ℕ) where
  pool : Pool I
  goal : Claims (j+1)
  path : HayateProductTree.Path (j+1) n
  rows : I → Level (j+1)

def prev (u : HayateProductTree.Path (j+1) (n+1)) : HayateProductTree.Path (j+1) n :=
  match u with | .step path _ => path

def last (u : HayateProductTree.Path (j+1) (n+1)) : Proof (j+1) (n+1) :=
  match u with | .step _ a => a

def left (u : Tree I j (n+1)) : Tree I j n :=
  ⟨u.pool,u.goal,prev u.path,fun i => parent (u.rows i)⟩

def right (u : Tree I j (n+1)) (r : Result (j+1) n) : Layer I j (n+1) :=
  (⟨u.pool,u.rows,r.point,r.values⟩,last u.path)

variable (jobs : j ≤ 2^53)

def run (u : Tree I j n) := play u.pool jobs u.goal u.path u.rows

def body (u : Tree I j (n+1)) (r : Result (j+1) n) :
    Script (Result (j+1) (n+1)) (HayateProductLayer.budget (n+1)) :=
  ((last u.path).play u.pool r.point r.values u.rows jobs).map fun c =>
    ⟨r.ok ∧ (last u.path).verify r.point r.values c,c.point,mix (last u.path).child c.mu⟩

theorem split : run (I := I) (n := n+1) jobs =
    fun u => (run jobs (left u)).bind (body jobs u) := by
  funext u
  obtain ⟨p,t,path,v⟩ := u
  cases path
  rfl

def tree : (n : ℕ) → Guide (run (I := I) (n := n) jobs)
  | 0 => Guide.whole _
  | n+1 => by
    rw [split]
    refine ((tree n).pull left).bind _ ?_
    let g := (layer (I := I) (k := n+1) jobs).pull
      (fun z : Tree I j (n+1) × Result (j+1) n => right z.1 z.2)
    exact g.map (B := Result (j+1) (n+1)) (fun z c =>
      ⟨z.2.ok ∧ (last z.1.path).verify z.2.point z.2.values c,
        c.point,mix (last z.1.path).child c.mu⟩)

abbrev Lookup (I : Type) (j n : ℕ) := Pool I × Data I j n

def guide (width : j+1 ≤ 18) (height : n+1 ≤ 31) :
    Guide (fun z : Lookup I j n => z.2.play z.1) := by
  let start := (Guide.whole (fun u : Pool I × (Fin (j+1) → Job I (n+1)) =>
    HayateGrand.draw u.1 height (j+1) u.2)).pull (fun z : Lookup I j n => (z.1,z.2.tasks))
  let tail := (tree (I := I) (j := j) (((Nat.le_succ j).trans width).trans (by decide)) n).pull
    (fun z : Lookup I j n × Coins (j+1) =>
      ⟨z.1.1,target z.1.2.tasks z.2,z.1.2.path,leaves z.1.2.tasks z.2⟩)
  refine start.bind _ ?_
  exact tail.map (B := Output j n) (fun z t => ⟨z.2,t⟩)

end
end FormalProof4FHE.HasteBoots.HayateGkrPrefix
