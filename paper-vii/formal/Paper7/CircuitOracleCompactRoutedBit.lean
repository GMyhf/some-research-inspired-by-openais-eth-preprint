import Paper7.CircuitOracleCompactPrimaryValue
import Paper7.CircuitOracleCompactGateRead
import Paper7.CircuitOracleCompactPointerRange
import Paper7.CircuitOracleCompactRewrite

namespace Paper7.CircuitLanguages.Relativized.CompactMemory
open Gates Counter.MarkScan WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords

structure InputState (c : Circuit w) (n : ℕ) (m : ℤ→Bool):Prop where
  enough:(entries c).length≤n
  memory_:Ready (memory (entries c)) m n (CircuitEncoding.Code.width w c.gates)

theorem InputState.bounds {w n : ℕ} {c : Circuit w} {m : ℤ→Bool} (H:InputState c n m):CircuitEncoding.Code.width w c.gates≤n ∧ c.gates≤n ∧ (names c).length≤n:=by
  have sz:(entries c).length=(File.write c).length:=by rw [←original_bytes c,List.length_map]
  have enough:=H.enough
  have ww:=Counter.CircuitPad.header_fits c
  have gg:=File.count_fit c
  have used_:(names c).length≤(entries c).length:=(size_eq c).trans_le (count_le ..)
  exact ⟨ww.trans (sz ▸ enough),gg.trans (sz ▸ enough),used_.trans enough⟩

def routed (N p b g u d : Term k):Formula k:=
  Formula.binary (· || ·) (primary N p b d) (gateDigit N p b g u d)

theorem routed_value (c : Circuit w) (N p b g u d : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (H:InputState c (N.eval v) m) (bb:b.eval v=CircuitEncoding.Code.width w c.gates) (gg:g.eval v=c.gates) (uu:u.eval v=(names c).length)
    (pn:p.eval v<(entries c).length) (dd:d.eval v≤bits (N.eval v))
    (live_:live (memory (entries c)) (p.eval v)=true):
    (routed N p b g u d).value v m=(CompactFile.rename (names c) (CompactWords.num (memory (entries c)) (p.eval v) (b.eval v))).testBit (d.eval v):=by
  let raw:=memory (entries c)
  let B:=b.eval v
  let a:=CompactWords.num raw (p.eval v) B
  have bounds:=H.bounds
  have bn:B≤N.eval v:=by dsimp [B];rw [bb];exact bounds.1
  have state_:Ready raw m (N.eval v) B:=by dsimp only [B,raw];rw [bb];exact H.memory_
  have head:CompactWords.num raw (B+1) B=w:=by dsimp [B];rw [bb];exact header_value c
  have cap:w+g.eval v≤2^B:=by change _≤2^(b.eval v);rw [bb,gg];have fit:=CircuitEncoding.Code.room w c.gates;omega
  have small:a<w+c.gates:=by
    have lt:=CompactFile.actual c ⟨p.eval v,pn⟩ live_
    dsimp [a,B];rw [bb];exact lt
  have prim:=primary_value c N p b d v m bb bn H.enough state_ pn dd live_
  have gt:=gate_value state_ p b g u d rfl bn (pn.trans_le H.enough) (gg ▸ bounds.2.1) (uu ▸ bounds.2.2) dd w head cap
  change (primary N p b d).value v m=if prim:a<w then _ else false at prim
  change (gateDigit N p b g u d).value v m=if w≤a ∧ a<w+g.eval v then _ else false at gt
  rw [routed,Formula.binary_value,prim,gt,CompactFile.rename,uu,gg]
  change ((if prim:a<w then ((names c).idxOf ⟨a,prim⟩).testBit (d.eval v) else false) || (if w≤a ∧ a<w+c.gates then ((names c).length+(a-w)).testBit (d.eval v) else false))=(if h:a<w then (names c).idxOf ⟨a,h⟩ else (names c).length+(a-w)).testBit (d.eval v)
  by_cases used:a<w
  · simp only [show ¬w≤a by omega,false_and,if_false,Bool.or_false,dif_pos used]
  · simp only [dif_neg used,show w≤a by omega,small,and_self,if_true,Bool.false_or]

end Paper7.CircuitLanguages.Relativized.CompactMemory
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.routed_value



