import Paper7.CircuitOracleCompactPrimaryRead
import Paper7.CircuitOracleCompactDenseCircuit

namespace Paper7.CircuitLanguages.Relativized.CompactMemory
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords Gates Counter.MarkScan

theorem key_rank (C : Circuit w) (r : ℕ) (active:flag (memory (entries C)) (CircuitEncoding.Code.width w C.gates) r=true):
    ∃p : {j // j∈reps C},p.val=r ∧
      (names C).idxOf (originalName C p)=CompactRank.count (flag (memory (entries C)) (CircuitEncoding.Code.width w C.gates)) r:=by
  have bound:r<(entries C).length:=by
    by_contra small
    exact Bool.noConfusion (active.symm.trans (tail_flags C r (by omega)))
  let p:{j // j∈reps C}:=⟨r,(member ..).mpr ⟨bound,(flag_iff ..).mp active⟩⟩
  exact ⟨p,rfl,dense_index C p⟩

theorem primary_value (C : Circuit w) (N p b d : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (bb:b.eval v=CircuitEncoding.Code.width w C.gates) (bn:b.eval v≤N.eval v) (sized:(entries C).length≤N.eval v)
    (H:Ready (memory (entries C)) m (N.eval v) (b.eval v)) (pn:p.eval v<(entries C).length)
    (dd:d.eval v≤bits (N.eval v)) (live_:live (memory (entries C)) (p.eval v)=true):
    let raw:=memory (entries C);let a:=CompactWords.num raw (p.eval v) (b.eval v)
    (primary N p b d).value v m=if prim:a<w then ((names C).idxOf ⟨a,prim⟩).testBit (d.eval v) else false:=by
  let raw:=memory (entries C)
  let B:=b.eval v
  let a:=CompactWords.num raw (p.eval v) B
  have head:CompactWords.num raw (B+1) B=w:=by dsimp [B];rw [bb];exact header_value C
  have all_:=primary_iff H p b d rfl bn (pn.trans_le sized) dd
  change (primary N p b d).value v m=if prim:a<w then ((names C).idxOf ⟨a,prim⟩).testBit (d.eval v) else false
  by_cases isInput:a<w
  · rw [dif_pos isInput];apply Bool.eq_iff_iff.mpr;rw [all_]
    let i:Fin w:=⟨a,isInput⟩
    have rank (r : ℕ) (mark:flag raw B r=true) (same:digits raw r B=digits raw (p.eval v) B):
        (names C).idxOf i=CompactRank.count (flag raw B) r:=by
      have Bsame:B=CircuitEncoding.Code.width w C.gates:=bb
      rw [Bsame] at mark
      obtain ⟨z,hz,idx⟩:=key_rank C r mark
      have v_:originalName C z=i:=by
        apply Fin.ext
        change CompactWords.num raw z.val (CircuitEncoding.Code.width w C.gates)=a
        rw [hz,←Bsame];exact congrArg FiniteThreshold.number same
      rw [v_,←Bsame] at idx
      exact idx
    constructor
    · rintro ⟨r,_,mark,eq,digit⟩;change ((names C).idxOf i).testBit (d.eval v)=true;rw [rank r mark eq];exact digit
    · intro digit
      obtain ⟨r,lo,fresh,eq⟩:=find_first raw B (p.eval v) live_ (by rw [head];exact isInput)
      have mark:flag raw B r=true:=(flag_iff ..).mpr fresh
      refine ⟨r,(lo.trans_lt pn).trans_le sized,mark,eq,?_⟩
      rw [←rank r mark eq];exact digit
  · rw [dif_neg isInput,←Bool.not_eq_true,all_]
    rintro ⟨r,_,mark,eq,_⟩
    have lt:=((flag_iff ..).mp mark).2.1
    change CompactWords.num raw r B<CompactWords.num raw (B+1) B at lt
    rw [head] at lt
    have same:CompactWords.num raw r B=a:=congrArg FiniteThreshold.number eq
    exact isInput (same ▸ lt)

end Paper7.CircuitLanguages.Relativized.CompactMemory
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.primary_value


