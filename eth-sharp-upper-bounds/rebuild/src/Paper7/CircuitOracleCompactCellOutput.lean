import Paper7.CircuitOracleCompactSlot

namespace Paper7.CircuitLanguages.Relativized.CompactOutput
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords CompactMemory PermissionUniversalPascal Gates Counter.MarkScan

def entry (N p b g u col d : Term k):Slot k:=
  choose (readLane p 0)
    (choose (readLane p 1) (common N u g d (.fixed false)) (common N u g d (routed N p b g u d)))
    (choose (readLane p 1) skip (singleton_ col (readLane p 2)))

def observed (b : ℕ) (e : Entry) (col d relative : ℕ):Option Bool:=match e.1 with
  | .literal=>if col=0 then some e.2 else none
  | .rest=>none
  | .dummy=>if d<b then some false else none
  | .live=>if d<b then some (relative.testBit d) else none

theorem entry_value (c : Circuit w) (N p b g u col d : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (H:InputState c (N.eval v) m) (bb:b.eval v=CircuitEncoding.Code.width w c.gates) (gg:g.eval v=c.gates)
    (uu:u.eval v=(names c).length) (inside:p.eval v<(entries c).length) (dd:d.eval v≤bits (N.eval v)):
    (entry N p b g u col d).see v m=observed (CircuitEncoding.Code.width (names c).length c.gates) (entries c)[p.eval v]
      (col.eval v) (d.eval v) (CompactFile.rename (names c) (CompactWords.num (memory (entries c)) (p.eval v) (b.eval v))):=by
  let i:=p.eval v
  let xs:=entries c
  let e:=xs[i]
  let n:=N.eval v
  let raw:=memory xs
  have raw_ (j : ℕ) (small:j≤2):lane m i j=lane raw i j:=H.memory_.lane _ _ (by
    have sz:=H.enough;change i<xs.length at inside;change xs.length≤n at sz;change i*3+j<flagBase n;unfold flagBase;omega)
  have tags_:=tags xs i inside
  have v_:=((position xs i inside).2 : lane raw i 2=e.2)
  have bounds:=H.bounds
  have gu:g.eval v≤N.eval v:=gg ▸ bounds.2.1
  have us:u.eval v≤N.eval v:=uu ▸ bounds.2.2
  have lo:(readLane p 0).value v m=lowTag e.1:=(read p 0 v m).trans ((raw_ 0 (by decide)).trans tags_.1)
  have hi:(readLane p 1).value v m=highTag e.1:=(read p 1 v m).trans ((raw_ 1 (by decide)).trans tags_.2)
  have bit:(readLane p 2).value v m=e.2:=(read p 2 v m).trans ((raw_ 2 (by decide)).trans v_)
  change _=observed _ e _ _ _
  rw [entry,see_choose,see_choose,see_choose,lo,hi]
  cases kind:e.1 with
  | literal=>simp only [lowTag,highTag,Bool.false_eq_true,if_false,see_single,bit,observed,kind]
  | rest=>simp only [lowTag,highTag,Bool.false_eq_true,if_false,if_true,see_skip,observed,kind]
  | dummy=>simp only [lowTag,highTag,if_true,observed,kind,common_value H.memory_ u g d _ us gu,uu,gg];rfl
  | live=>
    have actual:live raw i=true:=((position xs i inside).1).trans (by change (e.1==Mark.live)=true;rw [kind];rfl)
    have yes:=routed_value c N p b g u d v m H bb gg uu inside dd actual
    simp only [lowTag,highTag,if_true,Bool.false_eq_true,if_false,observed,kind,common_value H.memory_ u g d _ us gu,yes,uu,gg]

end Paper7.CircuitLanguages.Relativized.CompactOutput
#print axioms Paper7.CircuitLanguages.Relativized.CompactOutput.entry_value

