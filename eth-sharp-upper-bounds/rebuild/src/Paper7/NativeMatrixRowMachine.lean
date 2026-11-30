import Paper7.NativeMatrixRowLoop
import Paper7.NativeMatrixRowSource
import Paper7.NativeFamilyCompose

/-! A single finite-source program computes a full original matrix
row from its actual binary row/column geometry and assignment bytes. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
namespace Paper7.NativeMatrixRow
open NativeBinary NativeCauchy NativePackets NativeCauchyMachine NativeOriginalMatrix
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial BigOperators

def accumulator (w ell n a N:ℕ):ℕ:=dataBase a N+w*(ell*(n+1)+(n+1))
def temporary (w ell n a N:ℕ):ℕ:=accumulator w ell n a N+NativeJetStore.size w ell (n+1)
def bufferBase (w ell n a N:ℕ):ℕ:=temporary w ell n a N+NativeJetStore.size w ell (n+1)
def workBase (w ell n a N:ℕ):ℕ:=bufferBase w ell n a N+(2*(a+1)+w*(ell*(n+1)+(n+1)))

def flagBaseT (a N:Term k):Term k:=(a.plus (.constant 1)).plus (N.times (a.plus (.constant 1)))
def dataBaseT (a N:Term k):Term k:=(flagBaseT a N).plus N
def accumulatorT (w ell n a N:Term k):Term k:=(dataBaseT a N).plus (payloadT w ell n)
def temporaryT (w ell n a N:Term k):Term k:=
  (accumulatorT w ell n a N).plus (NativeJetStore.sizeT w ell (n.plus (.constant 1)))
def bufferT (w ell n a N:Term k):Term k:=
  (temporaryT w ell n a N).plus (NativeJetStore.sizeT w ell (n.plus (.constant 1)))
def workT (w ell n a N:Term k):Term k:=(bufferT w ell n a N).plus (sourceLengthT w ell n a)

def callArgs (w ell n a L t N:Term k):Fin 15→Term k:=
  ![w,ell,n,a,L,t,N,.constant 0,a.plus (.constant 1),dataBaseT a N,
    bufferT w ell n a N,workT w ell n a N,accumulatorT w ell n a N,
    temporaryT w ell n a N,flagBaseT a N]
@[irreducible] def machineFamily:Family 7:=Family.Window.place family
  (callArgs (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)) (.constant 0)

theorem argument_values (w ell n a L t N:ℕ):
    Family.Window.args (callArgs (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
      ![w,ell,n,a,L,t,N]=
      ![w,ell,n,a,L,t,N,0,a+1,dataBase a N,bufferBase w ell n a N,workBase w ell n a N,
        accumulator w ell n a N,temporary w ell n a N,(a+1)+N*(a+1)]:=by
  funext i
  fin_cases i <;>
    simp only [Family.Window.args,callArgs,Matrix.cons_val_zero',Matrix.cons_val_succ',
      flagBaseT,dataBaseT,accumulatorT,temporaryT,bufferT,workT,
      payload_value,source_length,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,
      dataBase,accumulator,temporary,bufferBase,workBase,NativeJetStore.size] <;> rfl

theorem source_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B N:ℕ} (G:Layout a B) (T:Word (a+1)) (p:Fin B) (i:Fin (G.rows p))
    (col:Fin N→Fin (G.cols p)) (bits:Fin N→Bool) (z:AlgebraWord f w ell):
    let xs:=sourceFile a (G.rowSlot p i).val (fun j=>(G.colSlot p (col j)).val) bits
      (PermissionJetInverseSource.file ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
    rep f hm degree (rows 0 (NativeBinary.memory xs)
      (machineFamily.rows ![w,ell,n,a,2^a,T.val,N])) (accumulator w ell n a N)
      (∑j:Fin N,if bits j then weights G T z p i (col j) else 0):=by
  let payload:=PermissionJetInverseSource.file ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  let xs:=sourceFile a (G.rowSlot p i).val (fun j=>(G.colSlot p (col j)).val) bits payload
  let m:=NativeBinary.memory xs
  have payloadLength:payload.length=w*(ell*(n+1)+(n+1)):=
    (PermissionJetInverseSource.raw ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)).1
  have input:=raw a (G.rowSlot p i).val (fun j=>(G.colSlot p (col j)).val) bits payload
  have fields:=(input.2.2.2.2)
  rw [payloadLength] at fields
  have computed:=value f hm degree G T p i col bits z m 0 (a+1) (dataBase a N)
    (bufferBase w ell n a N) (workBase w ell n a N) (accumulator w ell n a N)
    (temporary w ell n a N) ((a+1)+N*(a+1))
    (by simp only [accumulator,dataBase,Nat.zero_add];omega)
    (by simp only [accumulator,dataBase,Nat.mul_comm (a+1) N];omega)
    le_rfl (by simp only [accumulator,dataBase];omega) le_rfl le_rfl le_rfl
    input.2.1 input.2.2.1 fields input.2.2.2.1
  dsimp only
  rw [machineFamily,NativeFamilyCompose.zero_rows,argument_values]
  exact computed.2

#print axioms source_output
end Paper7.NativeMatrixRow
