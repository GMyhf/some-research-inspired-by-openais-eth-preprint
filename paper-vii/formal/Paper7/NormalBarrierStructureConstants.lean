import Paper7.NormalBarrierStatePath
import Mathlib.Algebra.BigOperators.Fin

/-! A bit-level schoolbook multiplier from the e^3 public structure
constants of a supplied basis. Each term explicitly reads three bits
and multiplies twice. The counted summations visit every coefficient. -/

noncomputable section
namespace Paper7.NormalBarrier.StatePath
open scoped BigOperators
open Module
variable {K:Type*} [Field K] [Algebra Bit K] {e:ℕ}

def constants (B:Basis (Fin e) Bit K) (i j k:Fin e) : Bit := B.repr (B i*B j) k

theorem coordinate_mul (B:Basis (Fin e) Bit K) (x y:K) (k:Fin e) :
    B.repr (x*y) k=∑i,∑j,B.repr x i*B.repr y j*constants B i j k := by
  have rep : x*y=∑i,∑j,(B.repr x i*B.repr y j) • (B i*B j) := by
    calc
      _ = (∑i,B.repr x i • B i)*(∑j,B.repr y j • B j) := congrArg₂ (·*·) (B.sum_repr x).symm (B.sum_repr y).symm
      _ = _ := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [mul_comm (B.repr y j)]
  rw [rep]
  simp [constants,Finsupp.finset_sum_apply,Finsupp.smul_apply]

def accumulate {I:Type*} (f:I→Bit×ℕ) : List I→Bit×ℕ
  | [] => (0,0)
  | i::rest =>
    let (v,t) := f i
    let (s,c) := accumulate f rest
    (v+s,t+c+1)

theorem accumulate_ok {I:Type*} (f:I→Bit×ℕ) (xs:List I) (n:ℕ) (ticks:∀i∈xs,(f i).2=n) :
    (accumulate f xs).1=(xs.map (fun i => (f i).1)).sum ∧ (accumulate f xs).2=xs.length*(n+1) := by
  induction xs with
  | nil => simp [accumulate]
  | cons i xs ih =>
    obtain ⟨eq,work⟩ := ih (fun j h => ticks j (List.mem_cons_of_mem _ h))
    simp [accumulate,eq,work,ticks i (by simp)]; ring

abbrev Coords (e:ℕ) := Vector Bit e
def coords (B:Basis (Fin e) Bit K) (x:K) : Coords e := Vector.ofFn (fun j => B.repr x j)

def row (T:Fin e→Fin e→Fin e→Bit) (x y:Coords e) (k:Fin e) : Bit×ℕ :=
  accumulate (fun i => accumulate (fun j => (x[i.val]*y[j.val]*T i j k,5)) (List.finRange e)) (List.finRange e)

theorem row_checked (T:Fin e→Fin e→Fin e→Bit) (x y:Coords e) (k:Fin e) :
    (row T x y k).1=∑i,∑j,x[i.val]*y[j.val]*T i j k ∧ (row T x y k).2=e*(6*e+1) := by
  let inner (i:Fin e) := accumulate (fun j => (x[i.val]*y[j.val]*T i j k,5)) (List.finRange e)
  have ih (i:Fin e) : (inner i).1=∑j,x[i.val]*y[j.val]*T i j k ∧ (inner i).2=6*e := by
    have h := accumulate_ok (fun j:Fin e => (x[i.val]*y[j.val]*T i j k,5)) (List.finRange e) 5 (by simp)
    simpa [inner,List.ofFn_eq_map,mul_comm] using h
  have h := accumulate_ok inner (List.finRange e) (6*e) (fun i _ => (ih i).2)
  change (accumulate inner _).1=_ ∧ (accumulate inner _).2=_
  simpa [←List.ofFn_eq_map,List.sum_ofFn,(fun i => (ih i).1)] using h

def multiply (T:Fin e→Fin e→Fin e→Bit) (x y:Coords e) : Coords e×ℕ :=
  let out := Vector.ofFn (row T x y)
  (out.map Prod.fst,(out.toList.map Prod.snd).sum)

theorem multiplication_correct (B:Basis (Fin e) Bit K) (x y:K) :
    (multiply (constants B) (coords B x) (coords B y)).1=coords B (x*y) ∧
    (multiply (constants B) (coords B x) (coords B y)).2=e*e*(6*e+1) := by
  constructor
  · apply Vector.ext; intro i hi
    simp only [multiply,Vector.getElem_map,Vector.getElem_ofFn,coords,(row_checked _ _ _ _).1]
    exact (coordinate_mul B x y ⟨i,hi⟩).symm
  · simp [multiply,Vector.toList_ofFn,(fun k => (row_checked (constants B) (coords B x) (coords B y) k).2),
      List.sum_ofFn,mul_assoc]

end Paper7.NormalBarrier.StatePath

#print axioms Paper7.NormalBarrier.StatePath.multiplication_correct
