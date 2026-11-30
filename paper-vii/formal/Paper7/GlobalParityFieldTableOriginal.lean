import Paper7.GlobalParityFieldTable
import Paper7.AlgebraPermissionExposedSliceFile

/-! The public multiplication array of the trace-one tower is printed
by a fixed ordinary binary transducer. Its sole numerical input is
the actual requested width. No coefficient or modulus is in the input. -/
noncomputable section
namespace Paper7.GlobalParityFieldMachine
open GlobalParityTowerWords GlobalParityBinaryTower GlobalParityTowerStructure GlobalParityFieldPlanes
open QuadraticVerifier.RankReduction.Tape PermissionExposedGrid4
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def cubed (m:Term k):=m.times (m.times m)
def first (m:Term k):=m.times (cubed m)
def place (m a b c:ℕ):=a*(m*m)+b*m+c
theorem output (i:ℕ) (B M:Term k) (v:Fin k→ℕ) (raw_:ℤ→Bool) (size_:M.eval v=width i)
    (a b c:Fin (width i)):
    let m:=width i;let dst:=B.eval v+m*(m*(m*m));let u:=rows 0 raw_ ((circuit B M).rows v)
    u (dst+place m a b c:ℕ)=bit (GlobalParityTowerStructure.raw i a b c):=by
  let m:=width i;let dst:=B.eval v+m*(m*(m*m))
  let j:=index (B.eval v) m m m m a b c
  have bounded_:j<GlobalParityPhysicalPlane.cost (geometry B M) v:=by
    have last_:=last_bound m a b c a.isLt b.isLt c.isLt
    change j<B.eval v+(M.eval v+1)*(M.eval v*(M.eval v*M.eval v))
    rw [size_];change j<B.eval v+(m+1)*(m*(m*m));rw [Nat.succ_mul];unfold j index;omega
  have get_:=constructed B M v raw_ j bounded_
  rw [size_] at get_
  have entry:tableRef raw_ (B.eval v) m j=plane m a b c:=decoded raw_ (B.eval v) m m a b c a.isLt b.isLt c.isLt
  change _=bit (GlobalParityTowerStructure.raw i a b c)
  rw [show dst+place m a b c=j by dsimp [dst,place,j,index];ring]
  exact get_.trans (entry.trans (true_plane i a b c))
theorem binary_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀i:ℕ,let m:=width i;let bits:=Fields.bits (f (RawFamily.binarySource (by decide:1≤252) ![m] []))
    bits.length=m*(m*m) ∧ ∀a b c:Fin m,bits[place m a b c]?=some (bit (GlobalParityTowerStructure.raw i a b c)):=by
  let M:Term 1:=.var 0;let B:Term 1:=.constant 0
  obtain ⟨D,o,f,C,e,run_,value⟩:=PermissionExposedSliceFile.ordinary (circuit B M) (by decide) (first M) (cubed M)
  refine ⟨D,o,f,C,e,run_,?_⟩;intro i
  let m:=width i;let v:Fin 1→ℕ:=![m]
  let ram:=rows 0 (memory []) ((circuit B M).rows v)
  change (Fields.bits (f (RawFamily.binarySource _ v []))).length=_ ∧ _
  rw [value];simp only [first,cubed,Term.times_value];change (view ram (m*(m*(m*m))) (m*(m*m))).length=m*(m*m) ∧ _
  rw [view_ofFn,List.length_ofFn];refine ⟨rfl,?_⟩;intro a b c
  have bound_:=last_bound m a b c a.isLt b.isLt c.isLt
  rw [view_ofFn,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact bound_),List.getElem_ofFn]
  apply congrArg some
  simpa only [B,M,v,Term.eval,Matrix.cons_val_zero,Nat.zero_add] using output i B M v (memory []) rfl a b c
#print axioms binary_file
end Paper7.GlobalParityFieldMachine
end
