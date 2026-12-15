module
public import FormalProof4FHE.HasteBoots.WhirHonestEncodedSetup

@[expose] public section
/-! Parameterize every bounded mask by exactly 228 main-domain
symbols per source row. No polynomial degree premise is needed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEncodedSymbols
open WhirGoldFour (K)
open WhirJointSource (Values)
open WhirHonestEncodedReader (Data)
open WhirHonestCodeword (Slots Word word tails degree fits recover)
noncomputable section

abbrev Symbols (r : ℕ) := Fin r → Fin 228 → K

variable {r : ℕ} (slots : Slots) (v : Values r) (ys : Symbols r)

def expand : Word r := fun i => Function.extend slots (ys i) (fun _ => 0)

def encode : Data r :=
  ⟨v,tails slots v (expand slots ys),degree slots v (expand slots ys)⟩

def extract (d : Data r) : Symbols r := fun i j => word d.rows d.mask i (slots j)

theorem roundtrip : extract slots (encode slots v ys) = ys := by
  funext i j
  unfold extract encode
  dsimp only
  rw [fits]
  exact slots.injective.extend_apply (ys i) (fun _ => 0) j

theorem complete (d : Data r) : encode slots d.rows (extract slots d) = d := by
  have eq := recover slots d.rows (expand slots (extract slots d)) d.mask d.bound
    (fun i j => (slots.injective.extend_apply (extract slots d i) (fun _ => 0) j).symm)
  unfold encode
  simp only [eq]

theorem injective : Function.Injective (encode slots v) :=
  Function.LeftInverse.injective (roundtrip slots v)

end
end FormalProof4FHE.HasteBoots.WhirHonestEncodedSymbols
