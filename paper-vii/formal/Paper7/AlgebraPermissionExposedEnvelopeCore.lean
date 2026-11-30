import Paper7.AlgebraPermissionExposedEnvelopeMeasure
import Paper7.AlgebraPermissionExposedEnvelopeMove
import Paper7.AlgebraPermissionExposedResponseRun

/-! Run the raw-response solver on the uniquely measured formula and
suffix of the original envelope, then write both occupied and zero
count bits to the ordinary file driver's designated window. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Paper7.PermissionExposedEnvelopeCore
open NativeBinary DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedEnvelopeFields
  PermissionExposedGeometry PermissionExposedNamedIncidence PermissionTransferRank PermissionTransferTables
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable

def Z:Term 5:=.var 0
def L:Term 5:=.var 1
def B:Term 5:=.var 2
def X:Term 5:=.var 3
def M:Term 5:=.var 4
def cap (z:Term d):=z.plus (.constant 1)
def dst (z:Term d):=(z.plus z).plus (.constant 2)
def keep (z:Term d):=(dst z).plus ((cap z).plus (cap z))
def base:Term 5:=(Z.plus Z).plus (.constant 1)
def width_:Term 5:=X.plus (.constant 1)
def off:Term 5:=L.plus (.constant 1)
def rem_:Term 5:=Z.minus off
def len:Term 5:=width_.plus rem_
def args (p P dt:ℕ):Fin 7→Term 5:=![B,M,L,X,.constant p,.constant P,.constant dt]
def solve (p P dt:ℕ):Family 5:=PermissionExposedCallReturn.program PermissionExposedResponseRun.program (args p P dt) (.constant 0) PermissionExposedNamedCount.width_ len base
def program (p P dt:ℕ):Family 5:=.seq (copyTemplate rem_ off (base.plus width_))
  (.seq (solve p P dt) (NativeMeasuredSlice.emit (.constant 0) width_ (cap Z) (dst Z)))

variable {n:ℕ} (F:CNF (Fin n))
local notation "h" => Fintype.card (Position F)
noncomputable def tail (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):List Bool:=
  if PermissionExposedResponseSource.early F then [] else PermissionExposedResponseTokens.wire (PermissionExposedNamedReply.replies F geo full j p P dt) (nrow h)

theorem computed (small:∀x,Fintype.card (Fiber F x)≤3) (three:∀c∈F,c.length≤3)
    (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ)
    (vars:n≤(wrap F (tail F geo full j p P dt)).length):
    let ys:=tail F geo full j p P dt;let v:=PermissionExposedEnvelopeMeasure.dim F ys;let z:=(wrap F ys).length
    let out:=rows 0 (memory (wrap F ys)) ((program p P dt).rows v)
    (∀i<z+1,out ((z+z+2)+i:ℕ)=decide (i<n+1)) ∧
      view out ((z+z+2)+(z+1)) (n+1)=BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  let ys:=tail F geo full j p P dt;let xs:=wrap F ys;let z:=xs.length;let m:=memory xs
  let v:=PermissionExposedEnvelopeMeasure.dim F ys;let q:=PermissionExposedRawPostFile.dim F p P dt
  let as:=PermissionExposedResponseSource.data F geo full j p P dt;let rest:=write F++ys
  let pre:=rows 0 m ((copyTemplate rem_ off (base.plus width_)).rows v)
  let mid:=rows 0 pre ((solve p P dt).rows v)
  have eq:as=PermissionExposedRawPostCore.preBytes F++ys:=rfl
  change n≤z at vars
  have book:z=((write F).length+1)+rest.length:=by dsimp only [z,xs,rest];rw [PermissionExposedEnvelopeFields.size,List.length_append]
  have ze:Z.eval v=z:=rfl
  have oe:off.eval v=(write F).length+1:=rfl
  have we:width_.eval v=n+1:=rfl
  have re:rem_.eval v=rest.length:=by change z-((write F).length+1)=_;omega
  have be:base.eval v=z+z+1:=rfl
  have para:Family.Window.args (args p P dt) v=q:=by funext i;fin_cases i <;> rfl
  have ln:len.eval v=as.length:=by
    change width_.eval v+rem_.eval v=_;rw [we,re,eq]
    simp only [PermissionExposedRawPostCore.preBytes,PermissionExposedPostState.blanks,rest,List.length_append,List.length_replicate,Nat.add_assoc]
  have real:view pre (base.eval v) as.length=as:=by
    have original:=PermissionExposedEnvelopeMove.input F ys (base.eval v) (by change z≤z+z+1;omega)
    dsimp only at original
    dsimp only [pre];rw [copy_template,re,oe,show (base.plus width_).eval v=base.eval v+(n+1) from rfl]
    rw [←ln];change view _ _ (width_.eval v+rem_.eval v)=_;rw [we,re]
    exact original.trans eq.symm
  have square:=PermissionExposedCallReturn.computed PermissionExposedResponseRun.program (args p P dt) (.constant 0) PermissionExposedNamedCount.width_ len base v pre as ln real
    (by rw [para];change n+1≤z+z+1+0;omega)
  dsimp only at square;rw [para] at square
  have result:view mid 0 (n+1)=BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=
    square.trans (PermissionExposedResponseRun.computed F small three geo full j p P dt)
  have mark:=NativeMeasuredSlice.written (.constant 0) width_ (cap Z) (dst Z) v mid
    (by change 0+(n+1)≤z+z+2;omega)
  dsimp only at mark ⊢;simp only [program,Family.rows,rows_append];exact ⟨mark.1,mark.2.trans result⟩

#print axioms computed
end Paper7.PermissionExposedEnvelopeCore
