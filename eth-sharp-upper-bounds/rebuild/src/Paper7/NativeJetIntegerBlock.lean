import Paper7.NativeJetIntegerPrint

/-! An in-place reusable integer block reads a complete existing binary
field, initializes its own unit and zero arrays, and preserves every
cell of the original prefix. -/
namespace Paper7.NativeJetInteger
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
  PermissionJetRingRegisters NativeJetBinaryPower Polynomial
open scoped Polynomial

def unsigned (w ell e a count b : ℕ):List Row:=
  prepare w ell e b++file w ell e (unitBase w b) a (startBase w ell e b) count
def unsignedEnd (w ell e count b : ℕ):=pos w ell e (startBase w ell e b) count

theorem unsigned_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell a count b : ℕ) (m : ℤ→Bool) (fit:a+count≤b+1):
    let out:=rows 0 m (unsigned w ell (n+1) a count b)
    (∀j:ℕ,j≤b → out j=m j) ∧
      rep f hm degree out (unsignedEnd w ell (n+1) count b)
        (number (fun i=>m (a+i:ℕ)) count:AlgebraWord f w ell):=by
  let e:=n+1;let d:=startBase w ell e b;let u:=unitBase w b
  let mid:=rows 0 m (prepare w ell e b)
  have first:=prepared f hm degree w ell b m
  have low:b+1≤d:=by unfold d startBase unitBase;omega
  have eq:number (fun i=>mid (a+i:ℕ)) count=number (fun i=>m (a+i:ℕ)) count:=by
    apply number_congr;intro i hi;exact first.1 _ (by omega)
  have result_:=run_ f hm degree mid u a d count le_rfl (fit.trans low) first.2.1 first.2.2 count le_rfl
  dsimp only at result_;rw [eq] at result_
  dsimp only;simp only [unsigned,rows_append]
  exact ⟨fun j hj=>(result_.1 j (by omega)).trans (first.1 j (by omega)),result_.2⟩

def unsignedT (w ell e a count b : Term k):Family k:=
  .seq (prepareT w ell e b) (fileT w ell e (unitT w b) a (startT w ell e b) count)
def unsignedEndT (w ell e count b : Term k):Term k:=posT w ell e (startT w ell e b) count

theorem unsigned_rows (w ell e a count b : Term k) (v : Fin k→ℕ):
    (unsignedT w ell e a count b).rows v=
      unsigned (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (count.eval v) (b.eval v):=by
  simp only [unsignedT,Family.rows,prepare_rows,file_rows,unitT,startT,sizeT,Term.plus,Term.times_value,
    Term.eval,Bin.eval,unsigned,unitBase,startBase,size]

theorem unsigned_end (w ell e count b : Term k) (v : Fin k→ℕ):
    (unsignedEndT w ell e count b).eval v=
      unsignedEnd (w.eval v) (ell.eval v) (e.eval v) (count.eval v) (b.eval v):=by
  simp only [unsignedEndT,posT,startT,unitT,sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,
    unsignedEnd,pos,startBase,unitBase,size]

#print axioms unsigned_value
#print axioms unsigned_rows
end Paper7.NativeJetInteger
