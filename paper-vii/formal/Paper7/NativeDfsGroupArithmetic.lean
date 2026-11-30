import Paper7.NativeDfsLagrangeSamples
import Paper7.NativeJetStore

/-! One completed child multiplies the running group product; one
completed address adds that product to its probe sum. Both operations
use the same finite ring and update every jet/extension coordinate. -/
noncomputable section
namespace Paper7.NativeDfsGroup
open NativeBinary FinitePrecision NativeDfsRing NativeDfsLagrange WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial PermissionCoordinateInput Polynomial
open scoped Polynomial

def pair {R:Type} (x y:R) (i:ℕ):R:=if i=0 then x else y
def combine {R:Type} [CommRing R] (times:Bool) (x y:R):R:=if times then x*y else x+y

def program (times:Bool) (w ell n:Term h):Family h:=
  let e:=offset n 1;let S:=NativeJetStore.sizeT w ell e;let t:=S.times (.constant 2);let b:=t.plus (w.times ((e.times e).times e))
  .seq (companion w n t b) (if times then NativeJetStore.productT w ell e (.constant 0) S t (.constant 0) b
    else NativeJetStore.linearT true w ell e (.constant 0) S (.constant 0) b)

theorem computed (times:Bool) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (wt et nt:Term h) (v:Fin h→ℕ) (dim:nt.eval v=n) (x y:AlgebraWord f (wt.eval v) (et.eval v)):
    let W:=wt.eval v;let L:=et.eval v;let S:=NativeJetStore.size W L (n+1)
    let xs:=source f hm deg 2 (pair x y)
    view (rows 0 (memory xs) ((program times wt et nt).rows v)) 0 S=xBlock W L (n+1) (array f hm deg (combine times x y)):=by
  let w:=wt.eval v;let ell:=et.eval v;let e:=n+1;let S:=NativeJetStore.size w ell e;let t:=S*2;let b:=t+w*(e*e*e)
  let m:=memory (source f hm deg 2 (pair x y));let mid:=rows 0 m (PermissionCompanionTable.tableRows w n t b)
  let E:=offset nt 1;let sz:=NativeJetStore.sizeT wt et E;let tt:=sz.times (.constant 2);let bb:=tt.plus (wt.times ((E.times E).times E))
  have ei:E.eval v=e:=congrArg (·+1) dim
  have size_:sz.eval v=S:=by dsimp only [sz,NativeJetStore.sizeT];rw [Term.times_value,Term.times_value,ei];rfl
  have tv:tt.eval v=t:=by rw [show tt=sz.times (.constant 2) from rfl,Term.times_value,size_];rfl
  have bv:bb.eval v=b:=by change tt.eval v+(wt.times ((E.times E).times E)).eval v=_;simp only [Term.times_value,ei,tv];rfl
  have fields:=source_fields f hm deg 2 (pair x y)
  have tab:=made_table f t m fields.2.2
  have precise (i:Fin 2):rep f hm deg mid (S*i.val) (pair x y i.val):=
    PermissionJetRingRegisters.unchanged f hm deg _ tab.1 (NativeHermiteMachine.before S i.val 2 i.isLt) (fields.2.1 i.val i.isLt)
  have ax:rep f hm deg mid 0 x:=by simpa only [Fin.val_zero,Nat.mul_zero,pair,if_pos rfl] using precise 0
  have by_:rep f hm deg mid S y:=by simpa only [Fin.val_one,Nat.mul_one,pair,if_neg (by decide:1≠0)] using precise 1
  have span:S+S≤b+1:=by dsimp [b,t];omega
  have first_:0+S≤b+1:=by omega
  dsimp only
  cases times with
  | true=>
    rw [program,if_pos rfl,Family.rows,rows_append,companion_rows,NativeJetStore.product_rows,ei,size_,tv,bv,dim]
    have r:=NativeJetStore.product_value f hm deg mid 0 S t 0 b x y ⟨first_,span,(Nat.le_succ _)⟩ first_ ax by_ tab.2
    exact NativeJetArrayFile.represented f hm deg _ _ _ r.2
  | false=>
    rw [program,if_neg (by decide:false≠true),Family.rows,rows_append,companion_rows,NativeJetStore.linear_rows,ei,size_,tv,bv,dim]
    have r:=NativeJetStore.linear_value f hm deg true mid 0 S 0 b x y first_ span first_ ax by_
    exact NativeJetArrayFile.represented f hm deg _ _ _ r.2
end Paper7.NativeDfsGroup
#print axioms Paper7.NativeDfsGroup.computed
