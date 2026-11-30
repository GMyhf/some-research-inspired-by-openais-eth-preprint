import Paper7.NormalBarrierTracePhysicalFieldProduct
import Paper7.NormalBarrierBinaryModulusTrace
import Paper7.NormalBarrierTracePhysicalRemainder

/-! A modular multiplication routine with its own initialization. Every
input word can start in arbitrary surrounding RAM. The procedure writes
a real zero flag, clears the accumulator and then evaluates its inputs. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape PermissionBareRecordRelation
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
attribute [local instance] Classical.propDecidable

def never_:Rel k:=.pure_ (.eq (.constant 0) (.constant 1))
def clean (n q x y base:Term k):Family k:=.seq (NativeGraphCounter.fill (n.plus (.constant 1)) base base never_)
  (productWord n q x y n base (base.plus (.constant 1)))
def resultAddress (n base:Term k):=base.plus ((Term.constant 1).plus ((n.plus n).times n))

theorem clean_product (n q x y base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (modulus a b:Row (d+1)) (N:n.eval v=d+1)
    (room:q.eval v+(d+1)≤base.eval v ∧ x.eval v+(d+1)≤base.eval v ∧ y.eval v+(d+1)≤base.eval v)
    (mod_:Encodes m (q.eval v) modulus) (A:Encodes m (x.eval v) a) (B:Encodes m (y.eval v) b):
    let out:=rows 0 m ((clean n q x y base).rows v)
    agree (base.eval v) out m ∧ Encodes out ((resultAddress n base).eval v) (multiply modulus a b).1:=by
  let init:=NativeGraphCounter.fill (n.plus (.constant 1)) base base never_
  let μ:=rows 0 m (init.rows v)
  have fill:=NativeGraphCounter.filled (n.plus (.constant 1)) base base never_ v m le_rfl
  have whole (j:ℕ) (lo:j<d+1+1):μ (base.eval v+j:ℕ)=false:=by
    apply (fill.2 j (by change j<n.eval v+1;omega)).trans;simp [never_,Rel.holds,Test.holds,Term.eval]
  have A':Encodes μ (x.eval v) a:=fun i=>(fill.1 _ (by have h:=i.isLt;omega)).trans (A i)
  have B':Encodes μ (y.eval v) b:=fun i=>(fill.1 _ (by have h:=i.isLt;omega)).trans (B i)
  have M':Encodes μ (q.eval v) modulus:=fun i=>(fill.1 _ (by have h:=i.isLt;omega)).trans (mod_ i)
  have zero:Encodes μ ((base.plus (.constant 1)).eval v) (zeroWord (d+1)):=by
    intro i
    have h:=whole (1+i.val) (by have bnd:=i.isLt;omega)
    change μ (base.eval v+1+i.val:ℕ)=_
    rw [Nat.add_assoc,h];simp [zeroWord,entry_packed,bit]
  have flag:μ (base.eval v)=false:=by simpa only [Nat.add_zero] using whole 0 (by omega)
  have got:=field_product n q x y base (base.plus (.constant 1)) v μ modulus a b N
    (by change q.eval v+(d+1)≤base.eval v+1 ∧ x.eval v+(d+1)≤base.eval v+1 ∧ y.eval v+(d+1)≤base.eval v+1 ∧ base.eval v<base.eval v+1;omega)
    M' A' B' flag zero
  simp only [clean,Family.rows,rows_append]
  have end_:(resultAddress n base).eval v=(base.plus (.constant 1)).eval v+((d+1)+(d+1))*(d+1):=by
    change base.eval v+(1+((n.plus n).times n).eval v)=base.eval v+1+_
    rw [Term.times_value];change base.eval v+(1+(n.eval v+n.eval v)*n.eval v)=_;rw [N];exact (Nat.add_assoc ..).symm
  refine ⟨fun i hi=>(got.1 i (by change i<base.eval v+1;omega)).trans (fill.1 i hi),end_.symm ▸ got.2.1⟩

theorem unit_fill (n i base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (a:Fin (d+1)) (N:n.eval v=d+1) (I:i.eval v=a.val):
    let F:=NativeGraphCounter.fill n base base (.pure_ (.eq index i.up))
    let out:=rows 0 m (F.rows v)
    agree (base.eval v) out m ∧ Encodes out (base.eval v) (packed (unit a)):=by
  have fill:=NativeGraphCounter.filled n base base (.pure_ (.eq index i.up)) v m le_rfl
  refine ⟨fill.1,?_⟩;intro j;apply (fill.2 j.val (by rw [N];exact j.isLt)).trans
  rw [entry_packed]
  have eq_:(Rel.pure_ (.eq index i.up)).holds (extend v j.val) m (base.eval v)↔j.val=a.val:=by
    change index.eval (extend v j.val)=i.up.eval (extend v j.val)↔_;rw [Term.lifted,index_value,I]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,eq_];by_cases h:j=a
  · subst j;simp [unit,bit]
  · have ne:j.val≠a.val:=fun x=>h (Fin.ext x)
    simp [unit,bit,Ne.symm h,ne]

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.clean_product
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.unit_fill

