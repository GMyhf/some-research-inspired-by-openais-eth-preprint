import Paper7.QuantumMeasuredGridRun
import Paper7.QuantumBareParameters

/-! The mask length is measured from the actual first input delimiter.
All incidence marks and free-rank counters are retained by a fixed
one-parameter ordinary compiler. Its address ceiling is computed from
the source program at the total original input length. -/
namespace Paper7.QuantumMeasuredBare
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumEndpointScan QuantumDoubledNames QuantumMeasuredSource QuantumMeasuredFlags
open NativeBinary NativeFamilyBounds WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages ResidueSlices
theorem retain {gs:List (Gate n)} {J:Finset (Fin n)} {l t b C K:ℕ} {q m:ℤ→Bool}
    (checked:Checked gs J l t b C m) (larger:C≤K) (keep:agree C q m):Checked gs J l t b K q:=by
  have tc:t≤C:=checked.before.trans ((Nat.le_add_right ..).trans checked.budget)
  have nt:=checked.wires
  have head:NativeUnaryHeader.headed q n:=⟨fun j hj=>(keep j ((hj.trans nt).trans_le tc)).trans (checked.delimiter.1 j hj),
    (keep n (nt.trans_le tc)).trans checked.delimiter.2⟩
  refine ⟨nt,head,checked.before,checked.budget.trans larger,transfer checked.graph (by omega) ?_,?_,?_⟩
  · intro j hj;change q ((t:ℤ)+j)=m ((t:ℤ)+j);rw [←Nat.cast_add];exact keep _ (by omega)
  · intro i;have h:=i.isLt;have end_:=checked.budget;unfold NativeGraphCounter.width at end_
    exact (keep _ (by omega)).trans (checked.flags i)
  · intro i hi j hj;exact (keep _ ((covered b n i j hi hj).trans_le checked.budget)).trans (checked.ranks _ hi _ hj)
def T:Term 1:=.var 0
def tot:Term 2:=.var 0
def N:Term 2:=.var 1
def kmax:Term 1:=(feeTerm T (termFee (top tot N))).plus (.constant 1)
def bare:Family 1:=QuantumBare.unary (init tot N) kmax
theorem unwrapped (F:Family 2) (keep:Term 1) (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    let bs:=bytes gs x z J;let v:=fun _:Fin 1=>bs.length;let m:=memory bs
    agree (keep.eval v) (rows 0 m ((QuantumBare.unary F keep).rows v)) (rows 0 m (F.rows (extend v n))):=by
  let bs:=bytes gs x z J;let v:=fun _:Fin 1=>bs.length;let m:=memory bs
  let l:=QuantumBare.L;let a:=QuantumBare.inc l;let b:=a.plus keep
  let K:=(NativeOneHotParameter.flagBase F a b).eval v
  have larger:bs.length+1+keep.eval v<K:=NativeFieldChoice.live_bound F a b v
  obtain ⟨size,_,_,header⟩:=layout gs x z J
  have small:n<bs.length+1:=by change bs.length=2*n+1+_ at size;omega
  have same:=NativeOneHotParameter.chosen F a b (NativeUnaryHeader.test (index 1)) v m n small (by
    intro j hj;apply NativeUnaryHeader.safe;change j<K;change j<bs.length+1 at hj;omega) (by
    intro j _;apply Bool.eq_iff_iff.mpr;rw [NativeUnaryHeader.tested,decide_eq_true_eq];exact header j)
  dsimp only;intro j hj;change j<keep.eval v at hj;exact same j (by omega)
theorem actual (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    let src:=bytes gs x z J;let l:=(write gs x z).length;let u:=fun _:Fin 1=>src.length;let v:=extend u n
    Checked gs J l src.length ((stop tot N).eval v) (kmax.eval u) (rows 0 (memory src) (bare.rows u)):=by
  let src:=bytes gs x z J;let u:=fun _:Fin 1=>src.length;let v:=extend u n
  have data_:=computed gs x z J tot N v rfl rfl
  have size:= (layout gs x z J).1;have small:n≤src.length:=by change src.length=2*n+1+_ at size;omega
  have cap: (top tot N).eval v≤kmax.eval u:=by
    have bnd:=term_bound (top tot N) v src.length (by intro i;fin_cases i <;>first | exact small | exact le_rfl)
    change _≤(feeTerm T (termFee (top tot N))).eval u+1;rw [fee_term];exact bnd.trans (Nat.le_succ _)
  have keep:=unwrapped (init tot N) kmax gs x z J
  exact retain data_ cap (fun j hj=>keep j (hj.trans_le cap))
#print axioms actual
end Paper7.QuantumMeasuredBare
