import Paper7.NormalBarrierSparseWalshCIRetain
import Paper7.NormalBarrierSparseWalshCIMeasurements

/-! Store the unmasked and bit-selected integer observations. Residual
measurements are obtained arithmetically from this fixed initial
bank and the sparse current approximation. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open QuadraticVerifier QuotientRecovery FastWalsh Finset
open scoped BigOperators Classical
variable {D B : Type*} [Fintype B]

abbrev Data (D B : Type*) (w : ℕ) := D→Option (Fin w)→B→ℤ

def select (f : Option (Fin w)) (x : X w→ℤ) : X w→ℤ :=
  match f with | none=>x | some j=>testBit j x

def observed (h : D→X w→B) (x : X w→ℤ) : Data D B w :=
  fun t f=>binsum (h t) (select f x)

def sense (C : X w→Bool) (H : D→(X w→ₗ[F]X r)) : Data D (X r) w :=
  fun t f b=>
    let a:=get (row C (H t) f).1 b
    match f with | none=>a/2^r | some _=>a/(2*2^r)

theorem sensed (C : X w→Bool) (H : D→(X w→ₗ[F]X r)) :
    sense C H=observed (fun t i=>H t i) (walsh C) := by
  funext t f b
  have v:=computed C (H t) f b
  cases f with
  | none=>
    change get (row C (H t) none).1 b/2^r=_
    rw [v];simp [observed,select,bucket,binsum]
  | some j=>
    change get (row C (H t) (some j)).1 b/(2*2^r)=_
    rw [v];simp [observed,select,bucket,binsum,←mul_assoc]

def bankSub (A B_ : Data D B w) : Data D B w := fun t f b=>A t f b-B_ t f b

omit [Fintype B] in
theorem observed_sub (h : D→X w→B) (x y : X w→ℤ) :
    observed h (fun i=>x i-y i)=bankSub (observed h x) (observed h y) := by
  funext t f b
  unfold observed bankSub binsum
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro i _
  by_cases z:h t i=b
  · simp only [if_pos z];cases f with
    | none=>rfl
    | some j=>by_cases v:i j=0 <;> simp [select,testBit,v]
  · simp [z]

def readGuess (A : Data D B w) (t : D) (b : B) := search (A t none b) (fun j=>A t (some j) b)
def readTop (A : Data D B w) (t : D) (addresses : List B) (k : ℕ) :=
  Largest.top (fun b=>(A t none b).natAbs) addresses k
def readUpdate (h : D→X w→B) (A : Data D B w) (t : D) (addresses : List B) (k : ℕ) :=
  put (h t) (readTop A t addresses k) (A t none) (readGuess A t)

omit [Fintype B] in
theorem read_update (h : D→X w→B) (r : X w→ℤ) (t : D) (addresses : List B) (k : ℕ) :
    readUpdate h (observed h r) t addresses k=estimate (h t) (retained (h t) r addresses k) r := rfl

def score [Fintype D] (A : Data D B w) := ∑p:D×B,|A p.1 none p.2|

theorem observed_score [Fintype D] (h : D→X w→B) (x : X w→ℤ) :
    score (observed h x)=l1 (sketch h x) := rfl

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.sensed
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.observed_sub
