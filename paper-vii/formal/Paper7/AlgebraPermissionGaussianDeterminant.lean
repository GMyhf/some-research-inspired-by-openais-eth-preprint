import Paper7.AlgebraPermissionGaussianBoot
import Paper7.AlgebraPermissionGaussianSweep
import Paper7.AlgebraPermissionGaussianCapacity

/-! One fixed deterministic transducer reads the actual integer matrix
bits, performs every Bareiss round on the same tape, and returns the
signed determinant in a standard ordinary output file. -/
namespace Paper7.PermissionGaussianMachine
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianMinors PermissionGaussianRun PermissionGaussianOffsets PermissionGaussianCapacity
  PermissionGaussianBootWords

def precT (N b:Term u):Term u:=((Term.constant 2).times (N.times (b.plus N))).plus (.constant 2)
def family:Family 2:=let N:Term 2:=.var 0;let k:=precT N (.var 1);let w:=k.plus (.constant 1)
  .seq (PermissionGaussianBoot.emit w N) (PermissionGaussianSweep.emit k N (oneT w N) N (startT w N))
def code_ (N b:ℕ):List Row:=let k:=precision N b;let w:=k+1
  PermissionGaussianBoot.code_ w N++PermissionGaussianSweep.code_ k N (PermissionGaussianBootWords.one w N) N (start w N)
def output (N b:ℕ):=let w:=precision N b+1
  PermissionGaussianFinish.output w (PermissionGaussianStages.close w N N (start w N))

theorem printed (v:Fin 2→ℕ):family.rows v=code_ (v 0) (v 1):=by
  simp only [family,Family.rows,PermissionGaussianBoot.printed,PermissionGaussianSweep.printed,precT,
    startT,oneT,capT,Term.plus,Term.times_value,Term.eval,Bin.eval,code_,PermissionGaussianBootWords.one,cap,start,precision,work,PermissionGaussianPhysicalCells.bits]

theorem stored (N b:ℕ) (Z:ZSquare N) (bound:Height Z b) (m:ℤ→Bool)
    (raw:PermissionGaussianTables.Holds (precision N b+1) 0 m Z):
    let w:=precision N b+1
    view (rows 0 m (code_ N b)) (output N b) w=encode w (Z.det:Word w):=by
  let W:=work N b;let k:=precision N b;let w:=k+1;let o:=PermissionGaussianBootWords.one w N;let s:=start w N
  let a:=rows 0 m (PermissionGaussianBoot.code_ w N)
  obtain ⟨table_,_,den,flag,par⟩:=PermissionGaussianBoot.result w Z m raw
  have ok:=PermissionGaussianSweep.running W N o N s a le_rfl (by rfl) (pack Z) 1 (by decide)
    (PermissionGaussianCapacity.original Z bound) (by rw [get_pack];exact table_)
    (by simpa only [Int.cast_one] using den) flag
  rw [code_,rows_append]
  apply ok.trans
  change encode w (PermissionGaussianFinish.signed (a (odd w s)) (PermissionGaussianRun.run N (pack Z) 1).1:Word w)=encode w (Z.det:Word w)
  rw [show a (odd w s)=false from par,PermissionGaussianRun.original]
  rfl

theorem result (N b:ℕ) (Z:ZSquare N) (bound:Height Z b):
    let w:=precision N b+1;let xs:=PermissionGaussianBoot.file w Z
    view (rows 0 (NativeBinary.memory xs) (code_ N b)) (output N b) w=encode w (Z.det:Word w):=
  stored N b Z bound _ (PermissionGaussianBoot.entries _ Z)


#print axioms stored
#print axioms result
end Paper7.PermissionGaussianMachine
