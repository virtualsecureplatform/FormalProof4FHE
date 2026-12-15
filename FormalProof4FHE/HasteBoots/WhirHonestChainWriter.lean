module
public import FormalProof4FHE.HasteBoots.WhirHonestBank

@[expose] public section
/-! Fill the top, fraction and layer messages from a source plan.
The challenge coordinates and circuit positions come from the input chain. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestChainWriter
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain Index)
open WhirTopFraction (Row Data cells rational)
open WhirHonestPointers (Plan top words)
open WhirGkrRewind (tree)
open WhirHonestFractionWords (word)
open WhirAuxBuilder (unmask)
noncomputable section

variable {s : Setup} {n m r : ℕ}

structure Flags (s : Setup) where
  evals : Row s → Fin 4 → Fin 4 → Bool
  sums : Row s → Fin 4 → Bool
  dens : Row s → Fin 4 → Bool
  invs : Row s → Fin 4 → Bool
  children : Index s → Row s → Fin 4 → Fin 4 → Bool

def canonical (s : Setup) : Flags s :=
  ⟨fun _ _ _ => false,fun _ _ => false,fun _ _ => false,fun _ _ => false,
    fun _ _ _ _ => false⟩

variable (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)

def initial : Data s := { c.stage.top with evals := top x a c.stage.draws f.evals }

def product (i : Row s) :=
  let h := cells s (initial c a x f) i
  unmask a h.q0 * unmask a h.q1

def header : Data s where
  evals := top x a c.stage.draws f.evals
  sums i := word i a 4 (rational (cells s (initial c a x f) i) a) (f.sums i)
  dens i := word i a 5 (product c a x f i) (f.dens i)
  invs i := word i a 6 (product c a x f i)⁻¹ (f.invs i)

def leaves := WhirGkrBooks.evaluate x.desc (words x) c.stage.draws

def layer (j : Index s) :=
  let t := tree (leaves c x) (j.val+1) j.isLt
  { c.layers j with
    children := WhirHonestLevels.children c j a t (f.children j)
    poly := WhirHonestLayerMessages.polys c j a t }

def write : Chain s n m :=
  { c with stage := { c.stage with top := header c a x f }
           layers := layer c a x f }

theorem fractions (i : Row s) : WhirHonestFractionWords.Written i (write c a x f) a :=
  ⟨⟨f.sums i,rfl⟩,⟨f.dens i,rfl⟩,⟨f.invs i,rfl⟩⟩

theorem coordinates (k : ℕ) (le : k ≤ s.layers) :
    WhirGkrTerminal.coordinates (write c a x f) k le =
      WhirGkrTerminal.coordinates c k le := by
  cases k <;> rfl

theorem polys (j : Index s) :
    ((write c a x f).layers j).poly = WhirHonestLayerMessages.polys (write c a x f)
      j a (tree (leaves c x) (j.val+1) j.isLt) := by
  rcases j with ⟨_|k,h⟩ <;> rfl

theorem levels : WhirHonestLevels.Written (write c a x f) a (leaves c x) :=
  ⟨fun j => ⟨f.children j,rfl⟩,polys c a x f⟩

theorem stable : write (write c a x f) a x f = write c a x f := by
  have eq : layer (write c a x f) a x f = layer c a x f := by
    funext j
    rcases j with ⟨_|k,h⟩ <;> rfl
  exact congrArg (fun ls => {write c a x f with layers := ls}) eq

end
end FormalProof4FHE.HasteBoots.WhirHonestChainWriter
