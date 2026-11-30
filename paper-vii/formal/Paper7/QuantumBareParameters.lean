import Paper7.QuantumCircuitEncoding
import Paper7.PermissionBareHeaderProgram
import Paper7.AlgebraPermissionExposedWidthRun
import Paper7.NativeFamilyWindowFile

/-! The compact raw circuit determines its own wire count and binary
wire-name width. A caller starts with the bare source and its measured
length. The address ceiling is derived from the continuation itself,
so the auxiliary dyadic table cannot change its original input. -/
namespace Paper7.QuantumBare
open QuantumCircuitFile QuantumFrontier QuantumCircuit NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages ResidueSlices
def inc (x:Term k):Term k:=x.plus (.constant 1)
theorem bitwidth (n:ℕ):Nat.clog 2 (n+1)=n.size:=by
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.size_le.mp le_rfl)
  · exact Nat.size_le.mpr (Nat.le_pow_clog (by decide) (n+1))
def cap (F:Family (k+1)) (s keep:Term k):Term k:=NativeFieldChoice.addressLimit F (inc (PermissionExposedMeasuredWidth.limit s)) keep
def withBits (F:Family (k+1)) (z keep:Term k):Family k:=
  PermissionExposedWidthRun.program F (cap F (inc z) keep) (inc z) keep
theorem exact_width (F:Family (k+1)) (z keep:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    agree (keep.eval v) (rows 0 m ((withBits F z keep).rows v)) (rows 0 m (F.rows (extend v (z.eval v).size))):=by
  let s:=inc z;let b:=cap F s keep
  let u:=inc (PermissionExposedMeasuredWidth.limit s)
  let q:=rows 0 m ((PermissionExposedWidthRun.prepare b s).rows v)
  have pos:0<s.eval v:=Nat.succ_pos _
  have run_:=PermissionExposedWidthRun.run F b s keep v m pos
  have eq:Nat.clog 2 (s.eval v)=(z.eval v).size:=bitwidth _
  have upper:(z.eval v).size<u.eval v:=by
    change _<(PermissionExposedMeasuredWidth.limit s).eval v+1
    rw [←eq,PermissionExposedMeasuredWidth.size]
    exact Nat.lt_succ_of_le (PermissionExposedMeasuredWidth.bounded _ pos).1
  have secure:=NativeFieldChoice.bounded F u keep v (z.eval v).size upper
  have larger:keep.eval v<b.eval v:=NativeFieldChoice.live_bound F u keep v
  intro j hj
  have free:=NativeFamilyMemory.congr_below (b.eval v) (F.rows (extend v (z.eval v).size)) q m secure run_.1 j (hj.trans larger)
  have live:=run_.2 j (Nat.lt_succ_of_lt hj)
  rw [eq] at live;exact live.trans free
def L:Term 1:=.var 0
def unary (F:Family 2) (keep:Term 1):Family 1:=
  NativeOneHotParameter.code F (inc L) ((inc L).plus keep) (NativeUnaryHeader.test (index 1))
theorem read_header (F:Family 2) (keep:Term 1) (gs:List (Gate n)) (x z:Basis n):
    let bs:=write gs x z;let v:=fun _:Fin 1=>bs.length;let m:=memory bs
    agree (keep.eval v) (rows 0 m ((unary F keep).rows v)) (rows 0 m (F.rows (extend v n))):=by
  let bs:=write gs x z;let v:=fun _:Fin 1=>bs.length;let m:=memory bs
  let K:=(NativeOneHotParameter.flagBase F (inc L) ((inc L).plus keep)).eval v
  have beyond:bs.length+1+keep.eval v<K:=NativeFieldChoice.live_bound F (inc L) ((inc L).plus keep) v
  have nl:n<bs.length+1:=by rw [show bs.length=3*n+1+gs.length*(4+2*n.size) from length_ gs x z];omega
  have unique_ (u:ℕ):NativeUnaryHeader.headed m u ↔ u=n:=by
    simpa only [m,bs,QuantumCircuitFile.write,List.append_assoc,List.cons_append,List.nil_append] using NativeUnaryHeader.unique_ u n (List.ofFn x++List.ofFn z++gs.flatMap record)
  have one:=NativeOneHotParameter.chosen F (inc L) ((inc L).plus keep) (NativeUnaryHeader.test (index 1)) v m n nl (by
    intro u hu;apply NativeUnaryHeader.safe;change u<K;change u<bs.length+1 at hu;omega) (by
    intro u _;apply Bool.eq_iff_iff.mpr;rw [NativeUnaryHeader.tested,decide_eq_true_eq];exact unique_ u)
  dsimp only;intro j hj;change j<keep.eval v at hj;exact one j (show j<K by omega)
def decoded (F:Family 3) (keep:Term 1):Family 1:=unary (withBits F (index 1) keep.up) keep
theorem original (F:Family 3) (keep:Term 1) (gs:List (Gate n)) (x z:Basis n):
    let bs:=write gs x z;let v:=fun _:Fin 1=>bs.length;let m:=memory bs
    agree (keep.eval v) (rows 0 m ((decoded F keep).rows v)) (rows 0 m (F.rows (extend (extend v n) n.size))):=by
  let v:=fun _:Fin 1=>(write gs x z).length;let m:=memory (write gs x z)
  have first_:=read_header (withBits F (index 1) keep.up) keep gs x z
  have second:=exact_width F (index 1) keep.up (extend v n) m
  dsimp only;intro j hj;apply (first_ j hj).trans
  exact second j (by rw [Term.lifted];exact hj)
#print axioms original
end Paper7.QuantumBare
