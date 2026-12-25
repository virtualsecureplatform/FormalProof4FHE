module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionProducts
public import FormalProof4FHE.HasteBoots.WhirGkrSchedule
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionGrowth
open InputIndexedOracle (Input World)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGkrLayout (Chain Index Layer)
open WhirGkrExecution (Wires muTag zkTag alphaTag rhoTag)
open WhirLookupRegistration (Setup)
open WhirForkExecution (Step Series scalar)
open WhirHonestLoop (Run parts done)
noncomputable section

open WhirGkrExecution (maskFrame step frame Draws Layers masksTag polyTag childTag)
open WhirNativeFractionReplay (Event Replay)
open WhirNativeFractionEvents (alpha rounds fold layer layers)
open WhirNativeFractionBounds (finish after finishAppend finishReplay)
open WhirNativeFractionProgram (program first mask)
open WhirGateWire (ordinal)
open WhirLookupLayout (slots)
open WhirNativeFractionCost (sumBefore)
open WhirGkrSchedule (polySize childSize)
variable {s : Setup} (wire : Wires s)

def reserve (s : Setup) :=
  let n := s.layers
  let r := n*(n+1)/2
  (2+2*n+r)*1360 + 62 + r*193 + n*(64+132*slots s.keys)

theorem ordinalCap (n : ℕ) : (ordinal n).length ≤ 9 :=
  NativeUsizeMessage.encode_length _

theorem maskCap (s : Setup) : (maskFrame s).length ≤ 62 := by
  rw [maskFrame,TranscriptFrame.encode_length]
  change 17 + masksTag.length + (ordinal _).length ≤ _
  rw [show masksTag.length = 36 by decide +kernel]
  exact Nat.add_le_add_left (ordinalCap _) _

theorem polyCap (j : Index s) (i : Fin (j.val+1)) :
    (step wire j i).extra.length ≤ 193 := by
  rw [WhirGkrSchedule.poly,polySize,show polyTag.length = 26 by decide +kernel]
  have a := ordinalCap (j.val+1)
  have b := ordinalCap i.val
  omega

theorem childCap (j : Index s) :
    (frame wire j).length ≤ 64+132*slots s.keys := by
  rw [WhirGkrSchedule.children,childSize,show childTag.length = 29 by decide +kernel,
    Nat.mul_comm (slots s.keys)]
  have a := ordinalCap (j.val+1)
  have b := ordinalCap (slots s.keys)
  omega

theorem uniformBound (xs : List Event) (c n : ℕ)
    (bound : ∀ x ∈ xs, x.extra.length + 2*x.tag.length + 1296 ≤ c) :
    finish n xs ≤ n + xs.length*c := by
  induction xs generalizing n with
  | nil => simp [finish]
  | cons x xs ih =>
    rw [finish,List.length_cons,Nat.succ_mul]
    have h := bound x (List.mem_cons_self ..)
    have t := ih (after n x) (fun y hy => bound _ (List.mem_cons_of_mem _ hy))
    unfold after at t ⊢
    omega

theorem oneLayer (j : Index s) (l : Layer s (j.val+1)) (n : ℕ) :
    finish n (layer wire j l) ≤
      n + 2*1360 + (j.val+1)*(1360+193) + (64+132*slots s.keys) := by
  let rs := rounds (step wire j) l.rho
  have bound (x : Event) (hx : x ∈ rs) :
      x.extra.length + 2*x.tag.length + 1296 ≤ 1360+193 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    change (step wire j i).extra.length + 2*rhoTag.length + 1296 ≤ _
    rw [show rhoTag.length = 22 by decide +kernel]
    have := polyCap wire j i
    omega
  have r := uniformBound rs (1360+193) (after n (alpha l.alpha)) bound
  have len : rs.length = j.val+1 := List.length_ofFn
  rw [len] at r
  change finish n (alpha l.alpha :: (rs ++ [fold wire j l.mu])) ≤ _
  rw [finish,finishAppend,finish,finish]
  simp only [after,alpha,fold,List.length_nil,show alphaTag.length = 27 by decide +kernel,
    show muTag.length = 23 by decide +kernel] at r ⊢
  have := childCap wire j
  omega

theorem allLayers (js : List (Index s)) (ls : Layers s) (n : ℕ) :
    finish n (layers wire js ls) ≤ n + js.length*(2*1360 + (64+132*slots s.keys)) +
      (js.map (fun j => j.val+1)).sum*(1360+193) := by
  induction js generalizing n with
  | nil => simp [layers,finish]
  | cons j js ih =>
    have step : layers wire (j::js) ls = layer wire j (ls j) ++ layers wire js ls := by
      rw [layers,List.map_cons,List.flatten_cons,layers]
    rw [step,finishAppend,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    have tail := ih (finish n (layer wire j (ls j)))
    have head := oneLayer wire j (ls j) n
    omega

theorem number (n : ℕ) : sumBefore (·+1) n = n*(n+1)/2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumBefore,ih,show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring]
    omega

theorem reserved (ds : Draws s) (n : ℕ) :
    finish n (program wire ds) ≤ n + reserve s := by
  have h := allLayers wire (List.finRange s.layers) ds.layers
    (after (after n (first ds.mu)) (mask s ds.zk))
  rw [List.length_finRange,WhirNativeFractionProducts.finSum s.layers (·+1),number] at h
  rw [program,finish,finish]
  simp only [after,first,mask,List.length_nil,reserve,show muTag.length = 23 by decide +kernel,
    show zkTag.length = 32 by decide +kernel] at h ⊢
  have cap := maskCap s
  rw [Nat.mul_add s.layers] at h
  omega

theorem space {w : World} {pr : Digest} {fuel : ℕ} {pre post log} {ds : Draws s}
    (h : Replay pr fuel w pre (program wire ds) post log) :
    post.length ≤ pre.length + reserve s := by
  rw [← finishReplay h]
  exact reserved _ ds _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionGrowth
