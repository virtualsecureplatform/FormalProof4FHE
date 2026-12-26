module
public import FormalProof4FHE.TFHE.PBSRootedBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rooted
open Double Triple.Dormant
open Cone (Slice rename includeGate demand slice)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock)
variable (os : List Op) (o : Op)
local notation "J" => slice n os [Prod.fst o,Prod.snd o]
local notation "C" => Slice.code (slice n (o::os) [0])

local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits t d ps)
variable {p q e b m r : ℕ}

variable {a i g u : ℕ}
local notation "D" => Cone.distinct n os

instance decidableFits (n g : ℕ) (os : List Op) : Decidable (fits n g os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o ps ih =>
    rw [fits]
    exact instDecidableAnd

theorem through42 (h : (D).length ≤ 1540) :
    (P).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      (D).length * (1/2^189) :=
  per bits t 42 rows os (e := 192) (i := 2) Hybrid.budget42 tent h
    (by decide) (by decide) (by decide +kernel)

theorem through44 (h : (D).length ≤ 1558) :
    (P).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤
      (D).length * (1/2^183) :=
  per bits t 44 rows os (e := 186) (i := 2) Hybrid.budget44 tent h
    (by decide) (by decide) (by decide +kernel)

theorem through46 (h : (D).length ≤ 1615) :
    (P).real (Set.ofPred (Tilt.failure bits t 46 os)) ≤
      (D).length * (1/2^164) :=
  per bits t 46 rows os (e := 167) (i := 2) Hybrid.budget46 tent h
    (by decide) (by decide) (by decide +kernel)

theorem through48 (h : (D).length ≤ 1666) :
    (P).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      (D).length * (1/2^147) :=
  per bits t 48 rows os (e := 150) (i := 2) Hybrid.budget48 tent h
    (by decide) (by decide) (by decide +kernel)

theorem eachStrong48 (h : fits n 1641 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^147) :=
  each bits t 48 rows os (e := 159) Hybrid.budget48 tent h
    (by decide) (by decide +kernel)

theorem through55 (h : (D).length ≤ 1804) :
    (P).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      (D).length * (1/2^101) :=
  per bits t 55 rows os (e := 104) (i := 2) Hybrid.budget55 tent h
    (by decide) (by decide) (by decide +kernel)

theorem joint55 (h : (D).length ≤ 1957) :
    (P).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      (1/2^40) :=
  joint bits t 55 rows os (e := 53) (i := 2) Hybrid.budget55 tent h
    (by decide) (by decide) (by decide +kernel)

theorem once55 (h : (D).length ≤ 1906) :
    (P).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      (1/2^57) :=
  joint bits t 55 rows os (e := 70) (i := 2) Hybrid.budget55 tent h
    (by decide) (by decide) (by decide +kernel)

theorem through69 (h : (D).length ≤ 1963) :
    (P).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤
      (D).length * (1/2^48) :=
  per bits t 69 rows os (e := 51) (i := 2) Hybrid.budget69 tent h
    (by decide) (by decide) (by decide +kernel)

theorem each69 (h : fits n 1965 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤
      os.length * (1/2^40) :=
  each bits t 69 rows os (e := 51) Hybrid.budget69 tent h
    (by decide) (by decide +kernel)

theorem eachStrong69 (h : fits n 1938 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤
      os.length * (1/2^48) :=
  each bits t 69 rows os (e := 60) Hybrid.budget69 tent h
    (by decide) (by decide +kernel)

theorem per72 (h : (D).length ≤ 1989) :
    (P).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      (D).length * (1/2^40) :=
  per bits t 72 rows os (e := 43) (i := 0) Hybrid.budget72 tent h
    (by decide) (by decide) (by decide +kernel)

theorem through72 (h : (D).length ≤ 1984) :
    (P).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      (D).length * (1/2^41) :=
  per bits t 72 rows os (e := 44) (i := 2) Hybrid.budget72 tent h
    (by decide) (by decide) (by decide +kernel)

theorem each72 (h : fits n 1962 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^40) :=
  each bits t 72 rows os (e := 52) Hybrid.budget72 tent h
    (by decide) (by decide +kernel)

theorem eachStrong72 (h : fits n 1959 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^41) :=
  each bits t 72 rows os (e := 53) Hybrid.budget72 tent h
    (by decide) (by decide +kernel)
end Circuit.Rooted
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
