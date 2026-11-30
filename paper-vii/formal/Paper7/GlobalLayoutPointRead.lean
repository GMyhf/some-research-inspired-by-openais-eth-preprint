import Paper7.GlobalLayoutPointsFile
import Paper7.NativeDfsRawFiles
import Paper7.NativeDfsFileArguments

/-! Read precisely the scalar coordinate of a requested derivative from
the finite interpolation file, charging the offset calculation and the
physical input and output word movement. -/
noncomputable section
namespace Paper7.GlobalLayout.PointRead
open NativeDfsControl NativeDfsControl.Files NativeBinary NativeDfsLagrange FinitePrecision
open PermissionJetRingRegisters PermissionCompanionPolynomial PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter Polynomial
open scoped Polynomial
structure Job where
  f:TruncatedProbeMenu.Base[X]
  hm:f.Monic
  n:ℕ
  deg:f.natDegree=n+1
  ir:Irreducible (f.map PermissionCoordinateUnramified.red)
  w:ℕ
  ell:ℕ
  N:ℕ
  row:ℕ
  hw:0<w
  hl:0<ell
  hn:0<N
  x:ℕ→AlgebraWord f w ell
  y:ℕ→AlgebraWord f w ell
  sep:NativeProbes.Separated (fun i:Fin N=>x i.val)
def dims (p:Job):Fin 5→ℕ:=![p.w,p.ell,p.n,p.N,p.row+1]
def body (p:Job):=PointsFile.source p.f p.hm p.deg p.N (p.row+1) p.x p.y
def file (p:Job):Word:=rawSource (by decide:5≤252) (dims p) (body p)
def P (p:Job):=(NativeProbes.interpolate (fun i:Fin p.N=>p.x i.val) (fun i=>p.y i.val))
def field_ (p:Job) (j:ℕ):=array p.f p.hm p.deg ((P p).coeff j)
def full (p:Job):Files.Word:=vectors p.w p.ell (p.n+1) (p.row+1) (field_ p)
def scalar (p:Job):FinitePrecision.Word p.w:=field_ p p.row 0 0
def word (p:Job):Files.Word:=encode p.w (scalar p)
theorem all_:Prints file full:=by
  obtain ⟨M,o,g,C,e,time,out⟩:=PointsFile.ordinary
  exact (copy file).raw time (fun p=>out p.f p.hm p.n p.deg ⟨p.ir⟩ p.w p.ell p.N _ p.hw p.hl p.hn p.x p.y p.sep)
def pos:Term 5:=(NativeJetStore.sizeT (.var 0) (.var 1) ((Term.var 2).plus (.constant 1))).times ((Term.var 4).minus (.constant 1))
def start (p:Job):ℕ:=NativeJetStore.size p.w p.ell (p.n+1)*p.row
theorem position (p:Job):pos.eval (dims p)=start p:=by
  rw [pos,Term.times_value];change _*(p.row+1-1)=_
  rw [Nat.add_sub_cancel];congr 1
  simp only [NativeJetStore.sizeT,Term.times_value];rfl
theorem scalar_view (p:Job):view (memory (full p)) (start p) p.w=word p:=by
  let w:=p.w;let e:=p.n+1;let l:=p.ell;let j:=p.row;let S:=NativeJetStore.size w l e
  let m:=memory (full p);let x:=field_ p
  have block:=block_view w l e (j+1) 0 x m (memory_view _) j (Nat.lt_succ_self _)
  dsimp only at block
  rw [Nat.zero_add] at block
  have len:(xBlock w l e (x j)).length=S:=(PermissionCoordinateInput.bytes ..).trans (Nat.mul_comm ..)
  have h:=PermissionCoordinateInput.field w (l*e) (S*j) 0 (fun z=>x j (z/e) (z%e)) m
    (Nat.mul_pos p.hl (Nat.succ_pos _)) (len.symm ▸ block)
  simpa only [Nat.zero_div,Nat.zero_mod,Nat.mul_zero,Nat.add_zero] using h
theorem printed:Prints file word:=by
  let ns:=fun p:Job=>![start p,p.w]
  have a:Prints file (fun p=>tally (start p)):=(rawTerm (by decide) dims body pos).congr (fun p=>congrArg tally (position p))
  have b:Prints file (fun p=>tally p.w):=rawTerm (by decide) dims body (.var 0)
  have fields (i:Fin 2):Prints file (fun p=>tally (ns p i)):=by fin_cases i <;>first|exact a|exact b
  let prep:=frame file (by decide:2≤252) ns full fields all_
  obtain ⟨D,o,g,C,e,clk,got⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 2) (by decide) (.var 0) (.var 1)
  apply prep.raw clk;intro p
  exact (got (ns p) (full p)).trans (scalar_view p)
end Paper7.GlobalLayout.PointRead
#print axioms Paper7.GlobalLayout.PointRead.printed
