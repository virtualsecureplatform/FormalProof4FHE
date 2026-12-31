module
public import FormalProof4FHE.HasteBoots.HayateJointRecovery
public import FormalProof4FHE.HasteBoots.HayateSwitchChoice

@[expose] public section
/-! Joint opening dialogue in the order used by Code::verify.
The initial rows have arbitrary width. Subsequent folds retain their
original power-of-two layouts and their two-word sumcheck messages. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign PublicCoin
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

variable {g : Fin 6 → Goldilocks} {a : Setup} {n : ℕ} {i : Fin 6}
    {Y : Type} [Fintype Y] {s : Route (plan (E := Ext) g a i)}

abbrev Point (i : Fin 6) := Fin (stage i).K.log2 → Ext
abbrev Claim (i : Fin 6) (n : ℕ) := Word i n × Point i × Scales n Ext

def weights (i : Fin 6) (x : Point i) : Input i → Ext := fun j => eqWeight x (idx i j)

def state (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) (c : Claim i n)
    (z : Samples i Ext) (r : Answers i n) (b : Scales n Ext) :
    (plan (E := Ext) g a i).State :=
  ⟨z,fun j => dot b (includeBase c.1 j),fun u => dot b (r u),
    weights i c.2.1, dot b c.2.2⟩

def afterAnswers (src : Source Y s) (draw : Sampler Y (Scales n Ext))
    (c : Claim i n) (z : Samples i Ext) (r : Answers i n) : Script Y :=
  @ite _ (¬success g a i c.1 (weights i c.2.1) c.2.2 z r) (Classical.propDecidable _)
    (.draw draw.one fun b => script src.coin s src.steps (state g a i c z r b))
    (.finish False)

def atClaim (src : Source Y s) (draw : Sampler Y (Scales n Ext)) (c : Claim i n) : Script Y :=
  .draw (first (s := s) src.steps).points.one fun z =>
  .send fun r : Answers i n => afterAnswers src draw c z r

def opening (src : Source Y s) (draw : Sampler Y (Scales n Ext)) : Script Y :=
  .send (atClaim src draw)

theorem answers_bound (src : Source Y s) (draw : Sampler Y (Scales n Ext))
    (ok : Good g a) (legal : s.Legal (2^268)) (width : n ≤ 1024)
    (c : Claim i n) (z : Samples i Ext)
    (hz : SamplesOK g a i (includeBase c.1) (weights i c.2.1) z)
    (r : Answers i n) :
    Dialogue.Protected (s.cost+1) (afterAnswers src draw c z r) := by
  unfold afterAnswers
  split
  case isFalse => exact fun _ => .reject id
  rename_i fail
  have no := fun h => fail (success_of_recovered ok (recover ok hz h))
  have bound := scales width hz r c.2.2 no
  intro play
  refine Bounded.step _ bound ?_
  intro b hb
  obtain ⟨strategy,eq⟩ := script_agrees src.coin s src.steps (state g a i c z r b) (play b)
  rw [eq]
  exact Route.sound legal strategy fun pass => hb (mem_filter.mpr ⟨mem_univ _,pass⟩)

theorem opening_bound (src : Source Y s) (draw : Sampler Y (Scales n Ext))
    (ok : Good g a) (legal : s.Legal (2^268)) (width : n ≤ 1024) :
    Dialogue.Protected (s.cost+2) (opening src draw) := by
  intro play
  let c : Claim i n := play.1
  have bound := points (i := i) ok width (includeBase c.1) (weights i c.2.1)
  refine Bounded.step _ bound ?_
  intro z hz
  have good : SamplesOK g a i (includeBase c.1) (weights i c.2.1) z :=
    Classical.byContradiction fun bad => hz
      ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem_univ _,bad⟩)
  exact answers_bound src draw ok legal width c z good (play.2 z).1 (play.2 z).2

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
