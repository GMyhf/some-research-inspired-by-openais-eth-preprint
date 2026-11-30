import Paper7.AlgebraPermissionExposedRawPostCore

/-! A single ordinary machine accepts the original compact formula
and the entire grid of raw native replies, with no interpolated
samples or per-query precisions in its parameter header. -/
set_option maxHeartbeats 2300000
namespace Paper7.PermissionExposedRawPostFile
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionTransferRank PermissionTransferTables
  PermissionExposedOrderedRaw PermissionExposedGeometry PermissionExposedOrderedReplies
  PermissionExposedOriginalCount PermissionExposedRawPostCore
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages ReductionLanguages
open scoped Matrix Classical

def B:Term 7:=.var 0
def M:Term 7:=.var 1
def L:Term 7:=.var 2
def X:Term 7:=.var 3
def P:Term 7:=.var 4
def H:Term 7:=.var 5
def D:Term 7:=.var 6
def edge:Term 8:=Preparation.ResidueSlices.index 7
def columns:Term 9:=Preparation.ResidueSlices.index 8
def body:Family 9:=PermissionExposedRawPostCore.family B.up.up M.up.up L.up.up X.up.up P.up.up H.up.up D.up.up edge.up columns
def family:Family 7:=PermissionExposedOccurrenceCounter.select_ B M L (PermissionTransferPublicSchedule.colsT edge body)
def dim {n:ℕ} (F:CNF (Fin n)) (p H dt:ℕ):Fin 7→ℕ:=![width n F.length,F.length,(PermissionIndexedFile.write F).length,n,p,H,dt]
noncomputable def source {n:ℕ} (F:CNF (Fin n)) (g:∀u:Sample (Fintype.card (Position F)),Geometry (query_ F u))
    (full:Sample (Fintype.card (Position F))→Bool) (j p H dt:ℕ):Input:=
  RawFamily.binarySource (by decide:7≤252) (dim F p H dt) (input F g full j p H dt)

theorem computed {n:ℕ} (F:CNF (Fin n)) (three:∀c∈F,c.length≤3)
    (g:∀u:Sample (Fintype.card (Position F)),Geometry (query_ F u)) (full:Sample (Fintype.card (Position F))→Bool) (j p H_ dt:ℕ):
    view (rows 0 (memory (input F g full j p H_ dt)) (family.rows (dim F p H_ dt))) (addr F) (n+1)=
      BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  let k:=Fintype.card (Position F);let v:=dim F p H_ dt;let u:=extend v k;let z:=extend u (ncol k)
  have first_:=PermissionExposedOccurrenceCounter.picked F B M L (PermissionTransferPublicSchedule.colsT edge body) v rfl rfl rfl
  have ev:edge.eval u=k:=by simp only [edge,u,Preparation.ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have second:=PermissionTransferPublicSchedule.cols edge body u
  rw [ev] at second
  have lifted (t:Term 7):t.up.up.eval z=t.eval v:=by simp only [z,u,Term.lifted]
  have eh:edge.up.eval z=k:=(Term.lifted ..).trans ev
  have cv:columns.eval z=ncol (edge.up.eval z):=by simp only [columns,z,Preparation.ResidueSlices.index,Term.eval,extend,Fin.lastCases_last,eh]
  have result_:=PermissionExposedRawPostCore.result_ F three g full j B.up.up M.up.up L.up.up X.up.up P.up.up H.up.up D.up.up edge.up columns z
    (lifted B) (lifted M) (lifted L) (lifted X) eh cv
  change view (rows 0 (memory (input F g full j p H_ dt)) ((PermissionExposedOccurrenceCounter.select_ B M L _).rows v)) _ _=_
  rw [first_,second]
  simpa only [lifted] using result_

theorem ordinary:∃A:Decider,∃out:Fin A.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin A out f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),(∀c∈F,c.length≤3)→
    ∀(g:∀u:Sample (Fintype.card (Position F)),Geometry (query_ F u))
      (full:Sample (Fintype.card (Position F))→Bool) (j p H dt:ℕ),
      let src:=source F g full j p H dt
      view (memory (Fields.bits (f src))) (RawFamily.outputBase src+addr F) (n+1)=
        BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  obtain ⟨A,out,f,C,e,print_,run⟩:=RawFamily.array_files family (by decide)
  refine ⟨A,out,f,C,e,print_,?_⟩;intro n F three g full j p H dt
  exact (run (dim F p H dt) (input F g full j p H dt) _ _).trans (computed F three g full j p H dt)

theorem length {n:ℕ} (F:CNF (Fin n)) (g:∀u:Sample (Fintype.card (Position F)),Geometry (query_ F u))
    (full:Sample (Fintype.card (Position F))→Bool) (j p H dt:ℕ):
    let k:=Fintype.card (Position F);let S:=PermissionExposedOrderedRaw.bound n F.length k p H dt+PermissionTransferPublicSchedule.w_ k
    (source F g full j p H dt).1=(width n F.length+F.length+2*(PermissionIndexedFile.write F).length+2*n+p+H+dt+
      nrow k*(2*(S+1))+2)*8:=by
  simp [source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,dim,
    input,preBytes,PermissionExposedPostState.blanks,PermissionExposedRawGrid.length_];ring

#print axioms ordinary
#print axioms length
end Paper7.PermissionExposedRawPostFile
