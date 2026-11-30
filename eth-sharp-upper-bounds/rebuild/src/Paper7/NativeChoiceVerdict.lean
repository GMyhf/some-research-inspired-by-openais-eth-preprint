import Paper7.NativeRangeAll
import Paper7.NativeFrequencyBatch
import Paper7.NativeBooleanMemory

/-! One total physical verifier initializes its own answer, checks
every code range, and then checks every original exponent field. -/
namespace Paper7.NativeChoiceVerdict
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages.Preparation NativeChoiceFrequency NativeBooleanMemory

def rangeArgs:Fin 5→Term 7:=![.var 0,(Term.var 1).plus (.constant 1),.var 2,.var 3,.var 6]
def rangeFamily:Family 7:=Family.Window.place NativeRangeAll.family rangeArgs (.constant 0)
def unitFamily:Family 7:=gateTemplate (.constant 0) (.constant 0) (.var 6) (fun _ _=>true)
def family:Family 7:=.seq unitFamily (.seq rangeFamily NativeFrequencyBatch.family)

theorem range_rows (v:Fin 7→ℕ):rangeFamily.rows v=NativeRangeAll.family.rows ![v 0,v 1+1,v 2,v 3,v 6]:=by
  rw [rangeFamily,NativeFamilyCompose.zero_rows]
  congr 1
  funext i;fin_cases i <;> rfl

set_option maxHeartbeats 1200000 in
theorem computed (s C N fields H exponents acc:ℕ) (m:ℤ→Bool) (codes:Fin N→ℕ) (values:ℕ→ℕ)
    (fieldfit:fields+(s+1)*N≤acc) (expfit:exponents+H*C≤acc) (width:C+1≤2^(s+1))
    (codeBounds:∀i,codes i<2^(s+1)) (expBounds:∀j,j<C → values j<2^H)
    (codeFields:∀i:Fin N,view m (fields+(s+1)*i.val) (s+1)=(BitStream.low (s+1) (codes i) []).reverse)
    (expFields:∀j,j<C → view m (exponents+H*j) H=(BitStream.low H (values j) []).reverse):
    let v:Fin 7→ℕ:=![s,C,N,fields,H,exponents,acc]
    let out:=rows 0 m (family.rows v)
    (∀j:ℕ,j<acc → out j=m j) ∧
      out acc=(decide (∀i:Fin N,codes i≤C) && decide (∀j:Fin C,values j.val=count codes (j.val+1))):=by
  let v:Fin 7→ℕ:=![s,C,N,fields,H,exponents,acc]
  let m0:=writeRow 0 m (gate 0 0 acc (fun _ _=>true))
  have keep0 (j:ℕ) (hj:j<acc):m0 j=m j:=by
    dsimp only [m0]
    rw [gate_value,if_neg (by omega)]
  have one:m0 acc=true:=by
    dsimp only [m0]
    rw [gate_value,if_pos rfl]
  have fields0:∀i:Fin N,view m0 (fields+(s+1)*i.val) (s+1)=(BitStream.low (s+1) (codes i) []).reverse:=by
    intro i
    have end_:fields+(s+1)*i.val+(s+1)≤acc:=by
      have h:=Nat.mul_le_mul_left (s+1) (show i.val+1≤N by have:=i.isLt;omega)
      rw [Nat.mul_add,Nat.mul_one] at h;omega
    exact (below_view m m0 acc _ _ keep0 end_).trans (codeFields i)
  let m1:=rows 0 m0 (rangeFamily.rows v)
  have range_:=NativeRangeAll.value s (C+1) N fields acc m0 fieldfit (by omega) width
  have keep1:∀j:ℕ,j<acc → m1 j=m j:=by
    intro j hj
    have at_:m1 j=m0 j:=by simpa only [m1,range_rows] using range_.1 j hj
    exact at_.trans (keep0 j hj)
  have rangeBit:m1 acc=decide (∀i:Fin N,codes i≤C):=by
    have bit:=range_.2
    have all_:(List.range N).all (fun j=>decide (ResidueSlices.number m0 (fields+(s+1)*j) (s+1)<C+1))=
        decide (∀i:Fin N,codes i≤C):=by
      rw [all_fin]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      apply forall_congr'
      intro i
      rw [NativeBinaryFieldNumber.exact m0 _ _ (codes i) (codeBounds i) (fields0 i)]
      exact Nat.lt_succ_iff
    rw [one,Bool.true_and,all_] at bit
    simpa only [m1,range_rows] using bit
  have fields1:∀i:Fin N,view m1 (fields+(s+1)*i.val) (s+1)=(BitStream.low (s+1) (codes i) []).reverse:=by
    intro i
    have end_:fields+(s+1)*i.val+(s+1)≤acc:=by
      have h:=Nat.mul_le_mul_left (s+1) (show i.val+1≤N by have:=i.isLt;omega)
      rw [Nat.mul_add,Nat.mul_one] at h;omega
    exact (below_view m m1 acc _ _ keep1 end_).trans (codeFields i)
  have exps1:∀j,j<C → view m1 (exponents+H*j) H=(BitStream.low H (values j) []).reverse:=by
    intro j hj
    have end_:exponents+H*j+H≤acc:=by
      have h:=Nat.mul_le_mul_left H (show j+1≤C by omega)
      rw [Nat.mul_add,Nat.mul_one] at h;omega
    exact (below_view m m1 acc _ _ keep1 end_).trans (expFields j hj)
  have batch:=NativeFrequencyBatch.value s C N fields H exponents acc m1 values fieldfit expfit expBounds exps1
  have all_:(List.range C).all (fun j=>decide (values j=PermissionExposedCompactRank.rank
      (fun i=>decide (view m1 (fields+(s+1)*i) (s+1)=(BitStream.low (s+1) (j+1) []).reverse)) N))=
      decide (∀j:Fin C,values j.val=count codes (j.val+1)):=by
    rw [all_fin]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    apply forall_congr'
    intro j
    rw [rank_count m1 s fields (j.val+1) codes codeBounds (by have:=j.isLt;omega) fields1]
  have bit:=batch.2
  rw [rangeBit,all_] at bit
  have whole:rows 0 m (family.rows v)=rows 0 m1 (NativeFrequencyBatch.family.rows v):=
    three unitFamily rangeFamily NativeFrequencyBatch.family v m
  dsimp only
  constructor
  · intro j hj
    exact (congrFun whole (j:ℤ)).trans ((batch.1 j hj).trans (keep1 j hj))
  · exact (congrFun whole (acc:ℤ)).trans bit

#print axioms range_rows
#print axioms computed
end Paper7.NativeChoiceVerdict
