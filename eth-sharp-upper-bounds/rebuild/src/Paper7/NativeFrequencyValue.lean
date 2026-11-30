import Paper7.NativeFrequencyMachine
import Paper7.NativeFamilySequencing

set_option maxHeartbeats 1600000

/-! Correctness of the complete physical frequency test, including
empty arrays, zero exponents, and original values larger than the count. -/
namespace Paper7.NativeFrequency
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionExposedCompactRank PermissionExposedShiftMachine

theorem computed (s candidate N fields H exponentAt sourceEnd x:ℕ) (m:ℤ→Bool)
    (fieldsfit:fields+(s+1)*N≤sourceEnd) (exponentfit:exponentAt+H≤sourceEnd)
    (bound:x<2^H) (input:view m exponentAt H=(BitStream.low H x []).reverse):
    let v:Fin 7→ℕ:=![s,candidate,N,fields,H,exponentAt,sourceEnd]
    let out:=rows 0 m (machine.rows v)
    (∀j:ℕ,j<sourceEnd → out j=m j) ∧
      out (accT.eval v)=decide (x=rank (fun j=>decide (view m (fields+(s+1)*j) (s+1)=
        (BitStream.low (s+1) candidate []).reverse)) N):=by
  let v:Fin 7→ℕ:=![s,candidate,N,fields,H,exponentAt,sourceEnd]
  let flags:=fun j=>decide (view m (fields+(s+1)*j) (s+1)=(BitStream.low (s+1) candidate []).reverse)
  let grid:=sourceEnd+N+1+(N+1)
  let pad:=grid+(N+1)*(N+1)
  let result:=pad+(H+N+1)
  have gA:gridT.eval v=grid:=rfl
  have pA:paddedT.eval v=pad:=by
    simp only [paddedT,Term.plus,Term.times_value,Term.eval,Bin.eval,gA]
    rfl
  have wA:widthT.eval v=H+N:=rfl
  have aA:accT.eval v=result:=by
    simp only [accT,Term.plus,Term.eval,Bin.eval,pA,wA]
    rfl
  have lA:lastT.eval v=grid+N*(N+1):=by
    simp only [lastT,Term.plus,Term.times_value,Term.eval,Bin.eval,gA]
    rfl
  have lastEnd:grid+N*(N+1)+(N+1)=pad:=by dsimp only [pad];ring
  have gfit:sourceEnd+N≤grid:=by dsimp only [grid];omega
  have pfit:grid≤pad:=Nat.le_add_right _ _
  have afit:pad≤result:=Nat.le_add_right _ _
  let m1:=rows 0 m (paintFlags.rows v)
  have first:=flags_value s candidate N fields sourceEnd result m fieldsfit (by omega)
  have keep1:∀j:ℕ,j<sourceEnd → m1 j=m j:=by
    simpa only [m1,flags_rows,aA] using first.1
  have flags1:∀j,j<N → m1 (sourceEnd+j:ℕ)=flags j:=by
    simpa only [m1,flags_rows,aA] using first.2
  let m2:=rows 0 m1 ((PermissionBarePrefixMachine.grid (.var 6) (.var 2)).rows v)
  have counted:=PermissionBarePrefixMachine.generated (.var 6) (.var 2) v m1 flags flags1
  have keep2:∀j:ℕ,j<sourceEnd → m2 j=m j:=by
    intro j hj
    exact (counted.1 j (by change j<sourceEnd+N;omega)).trans (keep1 j hj)
  have onehot:∀j,j≤N → m2 (grid+N*(N+1)+j:ℕ)=decide (j=rank flags N):=by
    intro j hj
    have exact_:=counted.2 N le_rfl j hj
    change m2 (spot grid (N+1) N j)=_ at exact_
    simpa only [PermissionExposedShiftMachine.spot,BooleanTree.Cuboid.index,Nat.one_mul,Nat.zero_mul,Nat.add_zero] using exact_
  have exponent2:view m2 exponentAt H=(BitStream.low H x []).reverse:=by
    apply Eq.trans ?_ input
    apply view_congr;intro j hj;exact keep2 _ (by omega)
  let m3:=rows 0 m2 ((NativeBinaryZeroExtend.code (.var 4) wideT (.var 5) paddedT).rows v)
  have padded:=NativeBinaryZeroExtend.value (.var 4) wideT (.var 5) paddedT v m2 x bound
    (by change exponentAt+H≤paddedT.eval v;rw [pA];omega) exponent2
  have keep3:∀j:ℕ,j<pad → m3 j=m2 j:=by
    intro j hj
    exact padded.1 j (Or.inl (by rw [pA];exact hj))
  have word3:view m3 pad (H+N+1)=(BitStream.low (H+N+1) x []).reverse:=by
    have word:=padded.2
    rw [pA] at word
    change view m3 pad (N+1+H)=(BitStream.low (N+1+H) x []).reverse at word
    rw [show N+1+H=H+N+1 by omega] at word
    exact word
  let m4:=writeRow 0 m3 (gate 0 0 result (fun _ _=>false))
  have keep4 (j:ℕ) (hj:j<result):m4 j=m3 j:=by
    dsimp only [m4]
    rw [gate_value,if_neg (by omega)]
  have zero:m4 result=false:=by
    dsimp only [m4]
    rw [gate_value,if_pos rfl]
  have word4:view m4 pad (H+N+1)=(BitStream.low (H+N+1) x []).reverse:=by
    apply Eq.trans ?_ word3
    apply view_congr;intro j hj;exact keep4 _ (by dsimp only [result];omega)
  have onehot4:∀j,j≤N → m4 (grid+N*(N+1)+j:ℕ)=decide (j=rank flags N):=by
    intro j hj
    exact (keep4 _ (by omega)).trans ((keep3 _ (by omega)).trans (onehot j hj))
  have nbound:N+1≤2^(H+N+1):=
    (Nat.lt_two_pow_self (n:=N+1)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have xbound:x<2^(H+N+1):=bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have comparison:=NativeOneHotCompare.value (H+N) N pad (grid+N*(N+1)) result result x (rank flags N) m4
    nbound xbound (count_le flags N) (by dsimp only [result];omega) (by omega) le_rfl word4 onehot4 zero
  have reset:rows 0 m3 ((gateTemplate (.constant 0) (.constant 0) accT (fun _ _=>false)).rows v)=m4:=by
    change writeRow 0 m3 (gate 0 0 (accT.eval v) (fun _ _=>false))=m4
    rw [aA]
  have whole:rows 0 m (machine.rows v)=rows 0 m4 (compare.rows v):=
    (NativeFamilySequencing.five paintFlags (PermissionBarePrefixMachine.grid (.var 6) (.var 2))
      (NativeBinaryZeroExtend.code (.var 4) wideT (.var 5) paddedT)
      (gateTemplate (.constant 0) (.constant 0) accT (fun _ _=>false)) compare v m).trans
        (congrArg (fun mem=>rows 0 mem (compare.rows v)) reset)
  have comparisonRows:compare.rows v=NativeOneHotCompare.family.rows
      ![H+N,N,pad,grid+N*(N+1),result,result]:=by
    rw [compare_rows,wA,pA,lA,aA]
    rfl
  have whole':rows 0 m (machine.rows v)=rows 0 m4 (NativeOneHotCompare.family.rows
      ![H+N,N,pad,grid+N*(N+1),result,result]):=
    whole.trans (congrArg (rows 0 m4) comparisonRows)
  dsimp only
  change (∀j:ℕ,j<sourceEnd → rows 0 m (machine.rows v) j=m j) ∧
    rows 0 m (machine.rows v) (accT.eval v)=decide (x=rank flags N)
  constructor
  · intro j hj
    exact (congrFun whole' (j:ℤ)).trans ((comparison.1 j (by omega) (by omega)).trans
      ((keep4 j (by omega)).trans ((keep3 j (by omega)).trans (keep2 j hj))))
  · have atResult:rows 0 m (machine.rows v) result=decide (x=rank flags N):=
      (congrFun whole' (result:ℤ)).trans comparison.2
    exact (congrArg (fun a:ℕ=>rows 0 m (machine.rows v) a) aA).trans atResult

#print axioms computed
end Paper7.NativeFrequency
