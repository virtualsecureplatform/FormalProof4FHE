module
public import FormalProof4FHE.HasteBoots.HayateRustFactor
public import FormalProof4FHE.HasteBoots.HayateStageOrder

@[expose] public section
/-!
# Packed product factors and the verifier's table numbers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustFactorTables
open HayateAtomic (F V)
open HayateMatrix (Point Certificate)
open HayateDeferredLayout (Source)
open HayateDeferredStages (Valid stages)
open HayateGeometry (Rotation Switching duplicated stride)
open HayateGeometryAddresses (digitTable keyTable productTable digit_at product_at key_at)
open HayateGeometryPlans (maps)
open HayateLocations (Version count keyCount block side)
open HayateStageOrder (width direct)
open HayateReadRows (Plan)
open HayateRustLanes (Served)
open HayateRustFactor (Placed Plain transformed variable_value main_part key_part raw)
open HayateProjection (halves)
open HayatePackedBlindKey (part)
open HayateHadamard (Input Factor Term Data)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {k r d n m : ℕ} {v : Version}
def spacing (b : Bool) (v : Version) := if b then width v else 26

def coefficient (b : Bool) (v : Version) (g j : ℕ) := spacing b v*g+j

def publicRow (b : Bool) (v : Version) (k j : ℕ) :=
  (if direct v k then (if b then 18 else 14) else spacing b v*k)+j

theorem direct_iff : direct v k = true ↔ v = .fused ∧ k = 1 := by
  cases v <;> simp [direct]

theorem main_width (v : Version) : spacing true v = stride v := by cases v <;> rfl

theorem pair_index (j : Fin 16) :
    8*side (halves.symm j).1+(halves.symm j).2.val = j.val := by
  obtain ⟨⟨b,i⟩,rfl⟩ := halves.surjective j
  rw [Equiv.symm_apply_apply]
  cases b
  · simpa [side] using (HayateProjection.halves_order i).1.symm
  · exact (HayateProjection.halves_order i).2.symm

theorem digit_twice (g : Fin k) (j : Fin 16) :
    duplicated v k (coefficient true v g.val j.val) := by
  cases v <;> simp only [duplicated,coefficient,spacing,ite_true,width,stride] <;>
    split_ifs <;> omega

theorem target_full (g : Fin k) :
    ¬duplicated v k (coefficient true v g.val 16) := by
  cases v <;> simp only [duplicated,coefficient,spacing,ite_true,width,stride] <;>
    split_ifs <;> omega

theorem key_full (j : Fin 16) :
    ¬duplicated v k (publicRow true v k j.val) := by
  cases v <;> simp only [duplicated,publicRow,direct_iff,spacing,ite_true,width,stride] <;>
    split_ifs <;> omega
section Main
variable {p : Plan (count v k)} (shape : Rotation v k p)
include shape

theorem left (g : Fin k) (h : Fin 16) :
    Placed p v k true (coefficient true v g.val h.val) (HayatePackedRotation.left v g h) := by
  intro a b j i
  rw [decide_eq_true (digit_twice g h),HayateLocations.shared]
  by_cases cut : j.val < 768
  · rw [ite_eq_left cut]
    have addr := digit_at shape g (halves.symm h).1 (part j cut) (halves.symm h).2
    rw [digitTable,pair_index] at addr
    rw [coefficient,main_width]
    refine ⟨_,addr,?_⟩
    simp only [HayatePackedRotation.left,HayatePackedOrder.row,transformed,
      HayatePackedColumns.digit,cut,↓reduceDIte,variable_value,main_part]
  rw [ite_eq_right cut]
  simp only [HayatePackedRotation.left,HayatePackedOrder.row,transformed,
    HayatePackedColumns.digit,cut,↓reduceDIte,map_zero]
  exact congrFun (map_zero HayateTransform.ntt) i

theorem target (g : Fin k) :
    Placed p v k true (coefficient true v g.val 16) (HayatePackedRotation.target v g) := by
  intro a b j i
  rw [decide_eq_false (target_full g),HayateLocations.full]
  by_cases cut : j.val < 768
  · rw [ite_eq_left cut]
    have addr := product_at shape g b (part j cut)
    rw [productTable] at addr
    rw [coefficient,main_width]
    refine ⟨_,addr,?_⟩
    simp only [HayatePackedRotation.target,HayatePackedOrder.row,transformed,
      HayateMainMap.value,cut,↓reduceDIte,variable_value,main_part]
    rfl
  rw [ite_eq_right cut]
  simp only [HayatePackedRotation.target,HayatePackedOrder.row,transformed,
    HayateMainMap.value,cut,↓reduceDIte,map_zero]
  exact congrFun (map_zero HayateTransform.ntt) i

theorem right (h : Fin 16) :
    Placed p v k false (publicRow true v k h.val) (HayatePackedRotation.right v k h) := by
  intro a b j i
  rw [decide_eq_false (key_full h),HayateLocations.full]
  by_cases cut : j.val < 768
  · rw [ite_eq_left cut]
    have addr := key_at shape b (part j cut) (halves.symm h).1 (halves.symm h).2
    rw [keyTable,pair_index] at addr
    simp only [publicRow,direct_iff,ite_true,main_width]
    refine ⟨_,addr,?_⟩
    simp only [HayatePackedRotation.right,HayatePackedOrder.row,HayatePackedRotation.keyValue,
      cut,↓reduceDIte,variable_value,raw]
  rw [ite_eq_right cut]
  simp only [HayatePackedRotation.right,HayatePackedOrder.row,
    HayatePackedRotation.keyValue,cut,↓reduceDIte,map_zero]

end Main
theorem keyLeft (g : Fin k) (j : Fin 13) :
    Plain true (HayateLocations.keyDigit g j) (HayatePackedSwitching.left g j) := by
  intro a b i
  simp only [HayatePackedSwitching.left,HayatePackedOrder.half,transformed,
    HayateKeyMap.digit,variable_value,key_part]

theorem keyTarget (g : Fin k) :
    Plain true (HayateLocations.increment g) (HayatePackedSwitching.target g) := by
  intro a b i
  simp only [HayatePackedSwitching.target,HayatePackedOrder.half,transformed,
    HayateKeyMap.value,variable_value,key_part]

theorem keyRight (v : Version) (k : ℕ) (j : Fin 13) :
    Plain false (HayateLocations.switchingKey v k j) (HayatePackedSwitching.right v k j) := by
  intro a b i
  simp only [HayatePackedSwitching.right,HayatePackedOrder.half,variable_value,raw]

theorem switch_label (v : Version) (k : ℕ) (j : Fin 13) :
    (HayateLocations.switchingKey v k j).val = publicRow false v k j.val := by
  simp only [HayateLocations.switchingKey,publicRow,direct_iff,Bool.false_eq_true,↓reduceIte]
  rfl
def termIndex {d : ℕ} : Term d → ℕ
  | none => d
  | some j => j.val

theorem termIndex_le (j : Term d) : termIndex j ≤ d := by
  cases j with
  | none => exact le_rfl
  | some i => exact i.isLt.le

def Provided {p : Plan r} {u : Source p} {b : Bool}
    (ok : Valid u b) (v : Version) (pt : Point n) : Input d k → V → Prop
  | .inl (j,g),ans => Served u ok true (coefficient b v g.val (termIndex j)) pt ans
  | .inr j,ans => Served u ok false (publicRow b v (k+1) j.val) pt ans

theorem rotation {p : Plan (count v (k+1))} {u : Source p} {ok : Valid u true}
    (shape : Rotation v (k+1) p) (layout : u.layout = some (maps v (k+1) p))
    (size : k+1 ≤ 1024) {pt : Point 18} {ans : V} {j : Input 16 k}
    (given : Provided ok v pt j ans) :
    Nonempty (Certificate ((HayatePackedRotation.product v size).tables j)
      ((stages u ok).request 18) pt ans) := by
  rcases j with (⟨(_|i),g⟩|i)
  · exact HayateRustFactor.main ok layout (target shape g) given
  · exact HayateRustFactor.main ok layout (left shape g i) given
  · exact HayateRustFactor.main ok layout (right shape i) given

theorem switching {p : Plan (keyCount (k+1))} {u : Source p} {ok : Valid u false}
    (shape : Switching (k+1) p) (size : k+1 ≤ 1024)
    {pt : Point 8} {ans : V} {j : Input 13 k} (given : Provided ok v pt j ans) :
    Nonempty (Certificate ((HayatePackedSwitching.product v size).tables j)
      ((stages u ok).request 11) pt ans) := by
  rcases j with (⟨(_|i),g⟩|i)
  · exact HayateRustFactor.key ok shape (keyTarget g) given
  · exact HayateRustFactor.key ok shape (keyLeft g i) given
  · apply HayateRustFactor.key ok shape (keyRight v (k+1) i)
    rw [switch_label]
    exact given
def Funded {p : Plan r} {b : Bool} {u : Source p} (ok : Valid u b)
    (v : Version) (e : HayateReadOpening.Entry r) (data : Data r d n m k) :=
  ∀ {pt : Point (n+1)} {ans : V} {j : Input m k}, Provided ok v pt j ans →
    Nonempty (Certificate (data.tables j) e.2 pt ans)

theorem funded_main {p : Plan (count v (k+1))} {u : Source p} {ok : Valid u true}
    {e : HayateReadOpening.Entry (count v (k+1))}
    (shape : Rotation v (k+1) p) (layout : u.layout = some (maps v (k+1) p))
    (eq : (stages _ ok).entry 18 = e) (size : k+1 ≤ 1024) :
    Funded ok v e (HayatePackedRotation.product v size) := by
  subst e
  intro pt ans j given
  exact rotation shape layout size given

theorem funded_key {p : Plan (keyCount (k+1))} {u : Source p} {ok : Valid u false}
    {e : HayateReadOpening.Entry (keyCount (k+1))}
    (shape : Switching (k+1) p) (eq : (stages _ ok).entry 11 = e)
    (v : Version) (size : k+1 ≤ 1024) :
    Funded ok v e (HayatePackedSwitching.product v size) := by
  subst e
  intro pt ans j given
  exact switching shape size given
end
end FormalProof4FHE.HasteBoots.HayateRustFactorTables
