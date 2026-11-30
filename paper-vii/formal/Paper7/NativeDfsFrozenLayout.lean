import Paper7.NativeDfsLagrangeSamples
import Paper7.NativeDfsOriginWord
import Paper7.NativeDfsLeafPortFile

/-! The creation precision of an inherited entry stays fixed. For a
higher-precision use the ordinary printer extends each coordinate's
actual little-endian word with zeros, in the original V,U order. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.FrozenInput
open FinitePrecision NativeBinary NativeFinite MainReconstruction Polynomial
open PermissionJetRingRegisters PermissionCoordinateInput PermissionCompanionPolynomial
open NativePhysicalSlots.File NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

def canonical (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w:ℕ) {p ell:ℕ} (x:AlgebraWord f p ell):AlgebraWord f w ell:=
  takeJet ell (JetEntrances.representative (fun j:Fin ell=>NativeWords.reduce (AdjoinRoot f) w
    (NativeWords.least (basis f hm deg) p (readJet ell j x))))

theorem coordinate (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w:ℕ) {p ell:ℕ} (x:AlgebraWord f p ell) (i:Fin ell) (j:Fin (n+1)):
    array f hm deg (canonical f hm deg w x) i j=((array f hm deg x i j).val:Word w):=by
  rw [component,canonical,read_take,JetEntrances.represented,coord_reduce,NativeWords.least_coords,component,map_natCast]
  rfl

def params (p w ell e:ℕ):Fin 4→ℕ:=![p,w,ell,e]
def count:Term 4:=(Term.var 2).times (.var 3)
def capacity:Term 4:=count.times (.var 0)
def budget:Term 4:=((count.plus (.var 0)).plus (.var 1)).plus (.constant 1)
def code_:Plan 4:=times count
  (.seq (interval ((Term.var (k:=4) 0).up.times index) (Term.var (k:=4) 0).up)
    (times ((Term.var (k:=4) 1).up.minus (Term.var (k:=4) 0).up) (literal [false])))

theorem extension (p w:ℕ) (le:p≤w) (x:Word p):encode w (x.val:Word w)=encode p x++List.replicate (w-p) false:=by
  rw [encode_cast,show w=p+(w-p) by omega,NativeBinaryGeometrySplit.low_split,Nat.div_eq_of_lt (ZMod.val_lt x),low_zero]
  simp only [Nat.add_sub_cancel_left]
  rfl

theorem printed (p w ell e:ℕ) (le:p≤w) (x:ℕ→ℕ→Word p):
    let v:=params p w ell e;let m:=memory (xBlock p ell e x)
    text_ (budget.eval v) m (capacity.eval v) code_ v=xBlock w ell e (fun i j=>((x i j).val:Word w)):=by
  let v:=params p w ell e;let N:=ell*e;let m:=memory (xBlock p ell e x);let U:=budget.eval v;let C:=capacity.eval v
  have cnt:count.eval v=N:=by rw [count,Term.times_value];rfl
  have lim:U=N+p+w+1:=by change count.eval v+p+w+1=_;rw [cnt]
  have cap:C=N*p:=by change (count.times _).eval v=_;rw [Term.times_value,cnt];rfl
  change text_ U m C (times count _) v=_
  rw [repeat_ _ _ _ _ _ _ (by rw [cnt];omega),cnt]
  apply List.flatMap_congr;intro i hi
  let z:=extend v i;have hit:i<N:=List.mem_range.mp hi
  have start_:((Term.var (k:=4) 0).up.times index).eval z=p*i:=by rw [Term.times_value,Term.lifted,index_value];rfl
  have wid:((Term.var (k:=4) 0).up).eval z=p:=by rw [Term.lifted];rfl
  have diff:((Term.var (k:=4) 1).up.minus (Term.var (k:=4) 0).up).eval z=w-p:=by
    change (Term.var (k:=4) 1).up.eval z-(Term.var (k:=4) 0).up.eval z=_
    rw [Term.lifted,Term.lifted];rfl
  have inside:p*i+p≤C:=by rw [cap,←Nat.mul_succ,Nat.mul_comm N p];exact Nat.mul_le_mul_left _ hit
  have data:=interval_ ((Term.var (k:=4) 0).up.times index) (Term.var (k:=4) 0).up U z m C (by rw [wid];omega)
    (by rw [start_,wid];exact inside)
  have piece:=field p N 0 i (fun j=>x (j/e) (j%e)) m hit (memory_view _)
  rw [start_,wid,show view m (p*i) p=_ from (show 0+p*i=p*i from Nat.zero_add _ ) ▸ piece] at data
  change text_ U m C (interval _ _) z++text_ U m C (times _ (literal [false])) z=_
  rw [data,repeat_ _ _ _ _ _ _ (by rw [diff];omega),diff,extension _ _ le]
  simp only [literal_,←List.map_eq_flatMap,List.map_const',List.length_range]

end Paper7.NativeDfsLeaf.FrozenInput
#print axioms Paper7.NativeDfsLeaf.FrozenInput.coordinate
#print axioms Paper7.NativeDfsLeaf.FrozenInput.printed
