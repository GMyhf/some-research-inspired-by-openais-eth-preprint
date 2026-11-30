import Paper7.NativeAKSPrimalityProgram

namespace Paper7.NativeAKSPrimalityGuard
open NativeAKS NativeBinary NativeAKSMachine WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def largeAt (dst:Term h):Term h:=dst.plus (.constant 1)
def inner (L n exponent dst:Term h):Family h:=NativeAKSPrimalityProgram.program L n exponent dst
def program (L n exponent dst:Term h):Family h:=
  .seq (NativeAKSScalarFlags.bigger (widthT L) (.constant 1) n (largeAt dst))
    (.seq (gateTemplate (.constant 0) (.constant 0) dst (fun _ _=>false))
      (NativeFamilyGuard.template (inner L n exponent dst) (largeAt dst)))

theorem checked (L n exponent dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (size:N<2^L.eval v)
    (nf:n.eval v+(widthT L).eval v≤dst.eval v) (ef:exponent.eval v+L.eval v≤dst.eval v)
    (nn:view m (n.eval v) ((widthT L).eval v)=BitStream.low ((widthT L).eval v) N [])
    (ne:view m (exponent.eval v) (L.eval v)=(BitStream.low (L.eval v) N []).reverse):
    let out:=rows 0 m ((program L n exponent dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out (dst.eval v)=decide N.Prime:=by
  have lv:(largeAt dst).eval v=dst.eval v+1:=rfl
  let first:=rows 0 m ((NativeAKSScalarFlags.bigger (widthT L) (.constant 1) n (largeAt dst)).rows v)
  let start:=writeRow 0 first (gate 0 0 (dst.eval v) (fun _ _=>false))
  have one:1<2^(widthT L).eval v:=by
    simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide:1<2) (width_bounds L v).1
  have large:=NativeAKSScalarFlags.bigger_checked (widthT L) (Term.constant 1) n (largeAt dst) v m N
    (width_bounds L v).1 one (number_fit L v N size) (by omega) nn
  have old:∀i:ℕ,i<dst.eval v → start i=m i:=by
    intro i hi
    simp only [start,gate_value,if_neg (by omega:(i:ℤ)≠dst.eval v)]
    exact large.1 i (by omega)
  have bit:start ((largeAt dst).eval v)=decide (1<N):=by
    simp only [start,gate_value,if_neg (by omega:((largeAt dst).eval v:ℤ)≠dst.eval v)]
    exact large.2
  have zero:start (dst.eval v)=false:=by simp only [start,gate_value,if_true]
  have nnNow:view start (n.eval v) ((widthT L).eval v)=BitStream.low ((widthT L).eval v) N []:=
    (below_view m start (dst.eval v) _ _ old nf).trans nn
  have neNow:view start (exponent.eval v) (L.eval v)=(BitStream.low (L.eval v) N []).reverse:=
    (below_view m start (dst.eval v) _ _ old ef).trans ne
  have later:dst.eval v<(NativeFamilyGuard.ceiling (inner L n exponent dst) (largeAt dst)).eval v:=by
    simp only [NativeFamilyGuard.ceiling,largeAt,Term.plus,Term.eval,Bin.eval]
    omega
  have guarded (i:ℕ) (hi:i≤dst.eval v):
      rows 0 start ((NativeFamilyGuard.template (inner L n exponent dst) (largeAt dst)).rows v) i=
        if decide (1<N) then rows 0 start ((inner L n exponent dst).rows v) i else start i:=by
    rw [NativeFamilyGuard.executed _ _ _ _ i (hi.trans_lt later),bit]
  simp only [program,Family.rows,rows_append,gateTemplate,Term.eval,rows]
  change (∀i:ℕ,i<dst.eval v → rows 0 start ((NativeFamilyGuard.template (inner L n exponent dst) (largeAt dst)).rows v) i=m i) ∧
    rows 0 start ((NativeFamilyGuard.template (inner L n exponent dst) (largeAt dst)).rows v) (dst.eval v)=decide N.Prime
  by_cases good:1<N
  · have run_:=NativeAKSPrimalityProgram.checked L n exponent dst v start N good size nf ef nnNow neNow
    constructor
    · intro i hi
      rw [guarded i hi.le,if_pos (by simpa only [decide_eq_true_eq] using good)]
      exact (run_.1 i hi).trans (old i hi)
    · rw [guarded (dst.eval v) le_rfl,if_pos (by simpa only [decide_eq_true_eq] using good)]
      exact run_.2
  · constructor
    · intro i hi
      rw [guarded i hi.le,if_neg (by simpa only [decide_eq_true_eq] using good)]
      exact old i hi
    · rw [guarded (dst.eval v) le_rfl,if_neg (by simpa only [decide_eq_true_eq] using good),zero]
      symm
      apply decide_eq_false_iff_not.mpr
      intro prime
      exact good prime.one_lt

end Paper7.NativeAKSPrimalityGuard
#print axioms Paper7.NativeAKSPrimalityGuard.checked
