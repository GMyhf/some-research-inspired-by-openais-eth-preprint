import Paper7.NativeMomentMachine
import Paper7.NativeFamilyJetCall
import Paper7.NativeSourceTriple

/-! A real moment call copies original index fields, witness bits
and monic coefficients from the caller, clears its own finite workspace
and writes the complete original moment to one live register. -/
namespace Paper7.NativeMomentCall
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell
  PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def lengthT (w n h N:Term k):Term k:=((N.times h).plus N).plus ((n.plus (.constant 1)).times w)
def parameters (w ell n h N count:Term k):Fin 6→Term k:=![w,ell,n,h,N,count]
@[irreducible] def call (w ell n h N count indexAt flagsAt coeffAt buffer base dest:Term k):Family k:=
  .seq (NativeSourceTriple.codeT (N.times h) N ((n.plus (.constant 1)).times w) indexAt flagsAt coeffAt buffer)
    (NativeFamilyJetCall.code NativeMoment.machineFamily (parameters w ell n h N count)
      w ell n (lengthT w n h N) buffer base (NativeMoment.accumulatorT w n h N) dest)

theorem length_value (w n h N:Term k) (v:Fin k→ℕ):
    (lengthT w n h N).eval v=N.eval v*h.eval v+N.eval v+(n.eval v+1)*w.eval v:=by
  simp only [lengthT,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem result_value (w n h N:Term k) (v:Fin k→ℕ):
    (NativeMoment.accumulatorT w n h N).eval v=NativeMoment.accumulator (w.eval v) (n.eval v) (h.eval v) (N.eval v):=by
  simp only [NativeMoment.accumulatorT,NativeMoment.tableBaseT,NativeMoment.accumulator,NativeMoment.tableBase,
    Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem parameters_value (w ell n h N count:Term k) (v:Fin k→ℕ):
    Family.Window.args (parameters w ell n h N count) v=
      ![w.eval v,ell.eval v,n.eval v,h.eval v,N.eval v,count.eval v]:=by
  funext i;fin_cases i <;> rfl

theorem called (w ell n h N count indexAt flagsAt coeffAt buffer base dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ} (degree:f.natDegree=r+1) (nd:n.eval v=r)
    (m:ℤ→Bool) (index:ℕ→ℕ) (bits:ℕ→Bool) (bounded:∀j,j<N.eval v → index j<2^(h.eval v))
    (indexfit:indexAt.eval v+N.eval v*h.eval v≤buffer.eval v)
    (flagsfit:flagsAt.eval v+N.eval v≤buffer.eval v)
    (coefffit:coeffAt.eval v+(r+1)*w.eval v≤buffer.eval v)
    (space:buffer.eval v+(lengthT w n h N).eval v≤base.eval v)
    (destfit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤base.eval v)
    (indices:view m (indexAt.eval v) (N.eval v*h.eval v)=NativeMoment.indexFile (h.eval v) (N.eval v) index)
    (flags:view m (flagsAt.eval v) (N.eval v)=NativeMoment.flagFile (N.eval v) bits)
    (coefficients:view m (coeffAt.eval v) ((r+1)*w.eval v)=
      NativeMoment.coefficientFile (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)):
    let out:=rows 0 m ((call w ell n h N count indexAt flagsAt coeffAt buffer base dest).rows v)
    (∀j:ℕ,j<buffer.eval v →
      (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤j) → out j=m j) ∧
      rep f hm degree out (dest.eval v)
        (NativeMoment.moment (AlgebraWord f (w.eval v) (ell.eval v)) (N.eval v) (count.eval v) index bits):=by
  let xs:=NativeMoment.sourceFile (h.eval v) (N.eval v) index bits
    (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)
  let prep:=NativeSourceTriple.code (N.eval v*h.eval v) (N.eval v) ((r+1)*w.eval v)
    (indexAt.eval v) (flagsAt.eval v) (coeffAt.eval v) (buffer.eval v)
  let mid:=rows 0 m prep
  have prepared:=NativeSourceTriple.value (N.eval v*h.eval v) (N.eval v) ((r+1)*w.eval v)
    (indexAt.eval v) (flagsAt.eval v) (coeffAt.eval v) (buffer.eval v) m indexfit flagsfit coefffit
  have len:(lengthT w n h N).eval v=xs.length:=by
    rw [length_value,nd]
    exact (NativeMoment.raw (h.eval v) (N.eval v) index bits
      (TruncatedProbeMenu.reduce (w.eval v)∘coeffs (n:=r) f)).1.symm
  have source:view mid (buffer.eval v) ((lengthT w n h N).eval v)=xs:=by
    rw [length_value,nd]
    exact prepared.2.trans (by rw [indices,flags,coefficients,List.append_assoc];rfl)
  have canonical:=NativeMoment.source_output f hm degree (w.eval v) (ell.eval v)
    (h.eval v) (N.eval v) (count.eval v) index bits bounded
  have target:rep f hm degree (rows 0 (NativeBinary.memory xs)
      (NativeMoment.machineFamily.rows (Family.Window.args (parameters w ell n h N count) v)))
      ((NativeMoment.accumulatorT w n h N).eval v)
      (NativeMoment.moment (AlgebraWord f (w.eval v) (ell.eval v)) (N.eval v) (count.eval v) index bits):=by
    rw [parameters_value,result_value,nd,NativeMoment.machineFamily,NativeMoment.all_printed]
    exact canonical
  have ran:=NativeFamilyJetCall.value NativeMoment.machineFamily (parameters w ell n h N count)
    w ell n (lengthT w n h N) buffer base (NativeMoment.accumulatorT w n h N) dest v f hm degree nd mid xs
    (NativeMoment.moment (AlgebraWord f (w.eval v) (ell.eval v)) (N.eval v) (count.eval v) index bits)
    len space source destfit target
  dsimp only
  rw [call]
  simp only [Family.rows,rows_append,NativeSourceTriple.printed,Term.times_value,Term.plus,Term.eval,Bin.eval,nd]
  refine ⟨?_,ran.2⟩
  intro j hj away
  exact (ran.1 j (by omega) away).trans (prepared.1 j hj)

#print axioms called
end Paper7.NativeMomentCall
