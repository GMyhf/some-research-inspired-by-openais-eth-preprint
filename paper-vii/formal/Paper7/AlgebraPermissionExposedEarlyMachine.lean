import Paper7.AlgebraPermissionExposedEarlySource

/-! The fixed ordinary postprocessor uses no oracle bytes for a
zero-occurrence core or a formula containing an empty clause. In all
other cases it reads the actual returned words and solves the full
original system. Its answer is one complete n+1-bit word. -/
set_option maxHeartbeats 1700000
namespace Paper7.PermissionExposedEarlyMachine
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedNamedIncidence
  PermissionExposedGeometry PermissionExposedOrderedReplies PermissionTransferRank PermissionExposedNamedCount
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical
attribute [local instance] Classical.propDecidable

local notation "X" => PermissionExposedRawPostFile.X
local notation "L" => PermissionExposedRawPostFile.L
local notation "B" => PermissionExposedRawPostFile.B
local notation "M" => PermissionExposedRawPostFile.M
local notation "solver" => PermissionExposedRawPostFile.family

def ceiling:Term 7:=NativeFamilyGuard.ceiling solver ((answer.plus width_).plus (width_.plus L))
def flag:Term 7:=PermissionExposedEarlyFlag.flag args ceiling
def dest:Term 7:=flag.plus (.constant 1)
def emptyLen:Term 7:=PermissionExposedOccurrenceCounter.bytes B M (.constant 0)
def prepared:Family 7:=PermissionExposedEarlyFlag.program args width_ ceiling
def none_:Family 7:=PermissionExposedEarlyWord.constant width_ X flag dest
def some_:Family 7:=.seq solver (PermissionExposedEarlyWord.mask width_ answer flag dest)
def program:Family 7:=.seq prepared (.branch emptyLen L none_ some_)

theorem reached {n:ℕ} (F:CNF (Fin n)) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀C∈F,C.length≤3)
    (g:∀u:Sample (Fintype.card (Position F)),Geometry (core F u)) (full:Sample (Fintype.card (Position F))→Bool)
    (j p P dt:ℕ):
    let v:=PermissionExposedRawPostFile.dim F p P dt
    let m:=memory (PermissionExposedEarlySource.data F g full j p P dt)
    view (rows 0 m (program.rows v)) (dest.eval v) (n+1)=BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  let v:=PermissionExposedRawPostFile.dim F p P dt;let xs:=PermissionExposedEarlySource.data F g full j p P dt
  let m:=memory xs;let pre:=rows 0 m (prepared.rows v);let reg:=rows 0 pre ((solver).rows v);let h:=Fintype.card (Position F)
  have nn:(X).eval v=n:=rfl
  have w:width_.eval v=n+1:=rfl
  have l:(L).eval v=(write F).length:=rfl
  have pars:Family.Window.args args v=PermissionExposedOriginalCount.dim F:=by funext i;fin_cases i <;> rfl
  have top:answer.eval v+width_.eval v+(width_.eval v+(L).eval v)<ceiling.eval v:=
    PermissionExposedParameterScan.room solver ((answer.plus width_).plus (width_.plus L)) v
  have high:ceiling.eval v≤flag.eval v:=Nat.le_add_right .. 
  have df:dest.eval v=flag.eval v+1:=rfl
  have before:=PermissionExposedEarlySource.old F g full j p P dt
  obtain ⟨pred,safe⟩:=PermissionExposedEarlyFlag.computed F three args width_ ceiling v m pars (w ▸ before)
    (by rw [←l];omega)
  have guard:pre (flag.eval v)=decide ([]∈F):=pred
  have e:emptyLen.eval v=(L).eval v ↔ h=0:=by
    rw [emptyLen,PermissionExposedOccurrenceCounter.value]
    change 3*width n F.length+1+F.length+0*(width n F.length+2)=(write F).length ↔ h=0
    exact (eq_comm (a:=_) (b:=_)).trans ((PermissionExposedSourceOrdinal.total_from_file F 0).trans eq_comm)
  dsimp only
  rw [program,Family.rows,rows_append,Family.rows]
  by_cases zero:h=0
  · rw [if_pos (e.mpr zero)]
    have done:=PermissionExposedEarlyWord.constant_ width_ X flag dest v pre (by omega)
    rw [w,nn,guard] at done
    apply done.trans;rw [PermissionExposedEarlySource.no_edges F zero]
    by_cases bad:[]∈F <;> simp [bad]
  · rw [if_neg (fun eq=>zero (e.mp eq)),some_,Family.rows,rows_append]
    have inside:Inside (ceiling.eval v) ((solver).rows v):=NativeFamilyGuard.inside_ceiling solver ((answer.plus width_).plus (width_.plus L)) v
    have held:reg (flag.eval v)=decide ([]∈F):=(NativeFamilyMemory.after _ _ pre inside _ high).trans guard
    have masked:=PermissionExposedEarlyWord.masked width_ answer flag dest v reg (by omega) (by omega)
    rw [w,held] at masked
    apply masked.trans
    by_cases bad:[]∈F
    · rw [decide_eq_true bad,if_pos rfl,PermissionExposedEarlySource.zero F bad]
    · rw [decide_eq_false bad,if_neg (by decide)]
      let other:=geometry_ F small three
      have source:xs=PermissionExposedRawPostCore.input F other full j p P dt:=by
        change (if h=0 ∨ []∈F then _ else _)=_
        rw [if_neg (by intro h;exact h.elim zero bad)]
        exact PermissionExposedNamedPost.actual F g other full j p P dt
      have equal:=NativeFamilyMemory.congr_below (ceiling.eval v) ((solver).rows v) pre m inside safe
      have checked:view reg (answer.eval v) (n+1)=view (rows 0 m ((solver).rows v)) (answer.eval v) (n+1):=by
        rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i;exact equal _ (by have:=i.isLt;omega)
      apply checked.trans
      change view (rows 0 (memory xs) ((solver).rows v)) (answer.eval v) (n+1)=_
      rw [source,located]
      exact PermissionExposedRawPostFile.computed F three other full j p P dt

#print axioms reached
end Paper7.PermissionExposedEarlyMachine
