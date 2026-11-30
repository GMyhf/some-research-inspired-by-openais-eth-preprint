import Paper7.NativeCyclicAllTests
import Paper7.NativeFamilyGuardTemplate

namespace Paper7.NativeAKSConditionalCyclic
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def goodAt (dst:Term h):Term h:=dst.plus (.constant 1)
def inner (w r n exponent dst len:Term h):Family h:=NativeCyclicMachine.allTests w r n exponent dst len
def guardAt (w r n exponent dst len:Term h):Term h:=NativeFamilyGuard.ceiling (inner w r n exponent dst len) (goodAt dst)
def program (w r n exponent rn big dst len:Term h):Family h:=
  .seq (gateTemplate (.constant 0) (.constant 0) dst (fun _ _=>false))
    (.seq (gateTemplate rn big (goodAt dst) (· && ·))
      (NativeFamilyGuard.template (inner w r n exponent dst len) (goodAt dst)))

theorem guard_later (w r n exponent dst len:Term h) (v:Fin h→ℕ):dst.eval v<(guardAt w r n exponent dst len).eval v:=by
  simp only [guardAt,NativeFamilyGuard.ceiling,goodAt,Term.plus,Term.eval,Bin.eval]
  omega

theorem computed (w r n exponent rn big dst len:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (rlarge:1<r.eval v) (positive:0<w.eval v) (nfit:N<2^w.eval v)
    (bounded:∀a<N,∀b<N,∀c<N,a*b+c<2^w.eval v) (size:N<2^len.eval v)
    (nf:n.eval v+w.eval v≤dst.eval v) (ef:exponent.eval v+len.eval v≤dst.eval v)
    (rf:rn.eval v<dst.eval v) (bf:big.eval v<dst.eval v)
    (nn:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N [])
    (ne:view m (exponent.eval v) (len.eval v)=(BitStream.low (len.eval v) N []).reverse)
    (rbit:m (rn.eval v)=decide (¬r.eval v∣N)) (bbit:m (big.eval v)=decide (r.eval v<N)):
    let out:=rows 0 m ((program w r n exponent rn big dst len).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out (dst.eval v)=
      (by classical exact decide (¬r.eval v∣N ∧ r.eval v<N ∧ CyclicTested N (r.eval v)):Bool):=by
  classical
  have gv:(goodAt dst).eval v=dst.eval v+1:=rfl
  let first:=writeRow 0 m (gate 0 0 (dst.eval v) (fun _ _=>false))
  let start:=writeRow 0 first (gate (rn.eval v) (big.eval v) ((goodAt dst).eval v) (· && ·))
  have firstOld:∀i:ℕ,i<dst.eval v → first i=m i:=by
    intro i hi
    simp only [first,gate_value,if_neg (by omega:(i:ℤ)≠dst.eval v)]
  have old:∀i:ℕ,i<dst.eval v → start i=m i:=by
    intro i hi
    simp only [start,gate_value,if_neg (by omega:(i:ℤ)≠(goodAt dst).eval v)]
    exact firstOld i hi
  have zero:start (dst.eval v)=false:=by
    simp only [start,gate_value,if_neg (by omega:(dst.eval v:ℤ)≠(goodAt dst).eval v),first,gate_value,if_true]
  have good:start ((goodAt dst).eval v)=(decide (¬r.eval v∣N) && decide (r.eval v<N)):=by
    simp only [start,gate_value,if_true]
    rw [firstOld _ rf,firstOld _ bf,rbit,bbit]
  have truth:(start ((goodAt dst).eval v)=true) ↔ (¬r.eval v∣N ∧ r.eval v<N):=by
    rw [good,Bool.and_eq_true]
    simp only [decide_eq_true_eq]
  have later:=guard_later w r n exponent dst len v
  have guarded (i:ℕ) (hi:i≤dst.eval v):
      rows 0 start ((NativeFamilyGuard.template (inner w r n exponent dst len) (goodAt dst)).rows v) i=
        if start ((goodAt dst).eval v) then rows 0 start ((inner w r n exponent dst len).rows v) i else start i:=
    NativeFamilyGuard.executed _ _ _ _ i (hi.trans_lt later)
  have nnNow:view start (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view m start (dst.eval v) _ _ old nf).trans nn
  have neNow:view start (exponent.eval v) (len.eval v)=(BitStream.low (len.eval v) N []).reverse:=
    (below_view m start (dst.eval v) _ _ old ef).trans ne
  simp only [program,Family.rows,rows_append,gateTemplate,Term.eval,rows]
  change (∀i:ℕ,i<dst.eval v → rows 0 start ((NativeFamilyGuard.template (inner w r n exponent dst len) (goodAt dst)).rows v) i=m i) ∧
    rows 0 start ((NativeFamilyGuard.template (inner w r n exponent dst len) (goodAt dst)).rows v) (dst.eval v)=
      decide (¬r.eval v∣N ∧ r.eval v<N ∧ CyclicTested N (r.eval v))
  by_cases yes:¬r.eval v∣N ∧ r.eval v<N
  · have bit:=truth.mpr yes
    have run_:=NativeCyclicMachine.all_tested w r n exponent dst len v start N rlarge yes.2 positive yes.1
      nfit bounded size nf ef nnNow neNow
    constructor
    · intro i hi
      rw [guarded i hi.le,if_pos bit]
      exact (run_.1 i hi).trans (old i hi)
    · rw [guarded (dst.eval v) le_rfl,if_pos bit]
      apply run_.2.trans
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h=>⟨yes.1,yes.2,h⟩,fun h=>h.2.2⟩
  · have bit:¬start ((goodAt dst).eval v)=true:=fun hit=>yes (truth.mp hit)
    constructor
    · intro i hi
      rw [guarded i hi.le,if_neg bit]
      exact old i hi
    · rw [guarded (dst.eval v) le_rfl,if_neg bit,zero]
      symm
      apply decide_eq_false_iff_not.mpr
      exact fun ⟨rn_,big_,_⟩=>yes ⟨rn_,big_⟩

end Paper7.NativeAKSConditionalCyclic
#print axioms Paper7.NativeAKSConditionalCyclic.computed
