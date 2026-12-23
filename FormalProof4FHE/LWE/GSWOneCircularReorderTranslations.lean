import FormalProof4FHE.LWE.GSWOneCircularReorderFixed

/-! # Fixed translations of the two halves of a binary LWE transcript -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Wide" => BatchTranscript (ZMod q) n (M+M)
local notation "Input" => BatchTranscript (ZMod q) d (M+M)
local notation "cut" => splitEquiv (ZMod q) n M M


def pad {m : ℕ} (W : BatchTranscript (ZMod q) d m) : BatchTranscript (ZMod q) n m :=
  (masks e (W.1,0), W.2)

omit [NeZero q] in
theorem pad_add {m : ℕ} (W : BatchTranscript (ZMod q) d m)
    (B : Masks q (n-d) m) (z : Fin m → ZMod q) :
    (masks e (W.1,B), W.2 + z) = pad e W + (masks e (0,B),z) := by
  refine Prod.ext ?_ rfl
  ext i j
  change Sum.elim W.1 B (e.symm i) j =
    Sum.elim W.1 (0 : Masks q (n-d) m) (e.symm i) j +
      Sum.elim (0 : Masks q d m) B (e.symm i) j
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u <;> simp
  · exact (add_zero _).symm
  · exact (zero_add _).symm

omit [NeZero q] in
theorem cut_add (x y : Wide) : cut (x+y) = cut x + cut y := by rfl

def shifted (z : Raw) (x : Raw) := liftObserver g n p D (x+z)

def test (z : Raw × Raw) (x : Input) :=
  let w := cut (pad e x)
  both (shifted g p D z.1) (shifted g p D z.2) w.1 w.2

theorem represent (a : Bits n) (L : Raw → ProbComp Bool)
    (h : L = mark g p D a ∨ L = liftObserver g n p D) :
    ∃ z : Raw, L = shifted g p D z := by
  rcases h with rfl | rfl
  · exact ⟨stamp g p a,rfl⟩
  · exact ⟨0,by funext x; simp [shifted]⟩

theorem uniform (a : Bits n) :
    score ($ᵗ Raw) (mark g p D a) = score ($ᵗ Raw) (liftObserver g n p D) := by
  let E := Equiv.addRight (stamp g p a)
  unfold score
  rw [probOutput_congr rfl (show evalDist (($ᵗ Raw) >>= mark g p D a) =
    evalDist (($ᵗ Raw) >>= liftObserver g n p D) from
      evalDist_bind_bijective_uniform_cross E E.bijective _)]

variable (X Y : ProbComp (BatchTranscript (ZMod q) d (errorCount g n p + errorCount g n p))) (b : ℝ)

theorem translated (hb : ∀ z, |delta X Y (test g p D e z)| ≤ b)
    (c : Wide) (a : Bits n) :
    4 * |delta X Y (fun w ↦ Complement.test g p D a (pad e w + c))| ≤ b := by
  let f := fun w : Input ↦ (cut (pad e w + c)).1
  let t := fun w : Input ↦ (cut (pad e w + c)).2
  refine limit _ _ _ X Y f t (uniform g p D a) b ?_
  intro L R hl hr
  obtain ⟨l,rfl⟩ := represent g p D a L hl
  obtain ⟨r,rfl⟩ := represent g p D a R hr
  have he : (fun w ↦ both (shifted g p D l) (shifted g p D r) (f w) (t w)) =
      test g p D e ((cut c).1+l,(cut c).2+r) := by
    funext w
    simp only [f,t,cut_add,Prod.fst_add,Prod.snd_add,test,both,shifted,add_assoc,gate]
  exact he.symm ▸ hb ((cut c).1+l,(cut c).2+r)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed
