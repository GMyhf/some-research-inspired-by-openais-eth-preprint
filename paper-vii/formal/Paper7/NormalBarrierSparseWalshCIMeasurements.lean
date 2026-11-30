import Paper7.NormalBarrierSparseWalshCIBuckets

/-! Exact deterministic non-adaptive sensing of a sparse integer Walsh
signal. One seed uses w+1 tables of circuit point values. They are
shared by all unmasked and bit-selected bin sums for that seed. -/
namespace Paper7.NormalBarrier.SparseWalshCI
open QuadraticVerifier TraceSlices QuotientRecovery FastWalsh
open scoped BigOperators Classical

noncomputable section
def address (h : X w→ₗ[F]X r) (flag : Option (Fin w)) (a : X r) : X w :=
  match flag with
  | none=>transpose h a
  | some i=>transpose h a+unit i

def sampleTable (C : X w→Bool) (h : X w→ₗ[F]X r) (flag : Option (Fin w)) :=
  tabulate r (fun a => indicator C (address h flag a))
def queries (C : X w→Bool) (h : X w→ₗ[F]X r) : ℕ := ∑flag,(sampleTable C h flag).2
def difference {w r : ℕ} (data : Option (Fin w)→Table ℤ r) (flag : Option (Fin w)) (a : X r) :=
  let base:=get (data none) a
  match flag with
  | none=>base
  | some i=>base-get (data (some i)) a

def processed {w r : ℕ} (data : Option (Fin w)→Table ℤ r) (flag : Option (Fin w)) :=
  transform (tabulate r (fun a=>(2:ℤ)^w*difference data flag a)).1
def row (C : X w→Bool) (h : X w→ₗ[F]X r) (flag : Option (Fin w)) :=
  processed (fun b=>(sampleTable C h b).1) flag

theorem sample_exact (C : X w→Bool) (h : X w→ₗ[F]X r) (flag : Option (Fin w)) :
    (∀a,get (sampleTable C h flag).1 a=indicator C (address h flag a)) ∧ (sampleTable C h flag).2=2^r :=
  reads _ _

theorem count (C : X w→Bool) (h : X w→ₗ[F]X r) : queries C h=(w+1)*2^r := by
  unfold queries
  simp only [(sample_exact C h _).2,Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem price (C : X w→Bool) (h : X w→ₗ[F]X r) : (∑b,(row C h b).2)=(w+1)*(r*2^r) := by
  have cost (b:Option (Fin w)) : (row C h b).2=r*2^r := (transform_exact _).2
  simp only [cost,Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem computed (C : X w→Bool) (h : X w→ₗ[F]X r) (flag : Option (Fin w)) (y : X r) :
    get (row C h flag).1 y=
      match flag with
      | none=>(2:ℤ)^r*bucket h (walsh C) y
      | some i=>2*((2:ℤ)^r*bucket h (testBit i (walsh C)) y) := by
  rw [row,processed,(transform_exact _).1]
  have tab (g : X r→ℤ) : get (tabulate r g).1=g := funext (reads r g).1
  rw [tab]
  cases flag with
  | none=>
    simp only [difference,(sample_exact ..).1,address,←boolean_read]
    exact recover_bucket h (walsh C) y
  | some i=>
    simp only [difference,(sample_exact ..).1,address,mul_sub,←boolean_read]
    exact doubled_bit_bucket h (walsh C) y i

end
end Paper7.NormalBarrier.SparseWalshCI
#print axioms Paper7.NormalBarrier.SparseWalshCI.computed
#print axioms Paper7.NormalBarrier.SparseWalshCI.count
#print axioms Paper7.NormalBarrier.SparseWalshCI.price
