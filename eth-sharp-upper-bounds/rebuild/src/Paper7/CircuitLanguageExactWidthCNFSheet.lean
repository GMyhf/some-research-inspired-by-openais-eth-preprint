import Paper7.CircuitLanguageExactWidthCNFAddressed

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open CircuitEncoding SharedCircuit BitStream Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CompactWords CompactMemory WitnessFields CompactOutput QuerySegments

def headingCell (N n j : Term k):Slot k:=selectWidth N (n.plus (.constant 1)) (WitnessRows.slot (headField N.up (last k) n.up) j.up)
theorem heading_slot (N n j : Term k) (v : Fin k→ℕ) (m raw : ℤ→Bool) {b : ℕ} (H:Ready raw m (N.eval v) b) (bound:n.eval v≤N.eval v):
    (headingCell N n j).see v m=(head (n.eval v))[j.eval v]?:=by
  let a:=addressWidth (n.eval v+1);let V:=extend v a
  have h:a≤N.eval v+1:=(width_small _).trans (by omega)
  have env:Ready raw m (N.up.eval V) b:=by simpa only [V,Term.lifted] using H
  rw [headingCell,selected_width _ _ _ _ _ _ H (by change n.eval v+1≤_;omega)]
  have good:=head_value N.up (last k) n.up V m raw env (by rw [Term.lifted,Term.lifted];unfold bits;omega)
    (by simp only [V,last_at,Term.lifted];unfold bits;omega) (by simp only [V,Term.lifted,last_at,a])
  simpa only [V,Term.lifted] using WitnessRows.slot_value _ _ _ _ good j.up

def cells (s : Shape k) (n j : Term k):Slot k:=WitnessRows.before n s.g
  (originalGate s (s.g.minus (n.plus (.constant 1))) j)
  (CompactOutput.branch n s.g (outputClause s j) (CompactOutput.branch n (s.g.plus (.constant 1)) (WitnessRows.slot (lit [false]) j) skip))

theorem tail_slot (c : Circuit (Fin w)) (s : Shape k) (n j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known c s v m):
    let end_:=clauseCode w c.gates [(route w 0 (Code.address c.output),true)]
    (cells s n j).see v m=((packets w c.gates c.table 0++[end_,[false]])[n.eval v]?).bind (fun row=>row[j.eval v]?):=by
  dsimp only
  have len:=packets_count c.table c.gates 0
  rw [cells,WitnessRows.before_value,h.gates]
  by_cases small:n.eval v<c.gates
  · rw [if_pos small,List.getElem?_append_left (by rwa [len]),packet_at c.table c.gates 0 _ small,Option.bind_some]
    let i:=s.g.minus (n.plus (.constant 1))
    have i_:i.eval v=c.gates-1-n.eval v:=by change s.g.eval v-(n.eval v+1)=_;rw [h.gates];omega
    have inside:i.eval v<c.gates:=by rw [i_];omega
    have act:=original_gate c s i j v m h inside
    simpa only [i_,Nat.zero_add] using act
  · rw [if_neg small,see_branch,see_branch,h.gates,List.getElem?_append_right (by rw [len];omega),len]
    have step:(s.g.plus (.constant 1)).eval v=c.gates+1:=by change s.g.eval v+1=_;rw [h.gates]
    rw [step]
    by_cases last_:n.eval v=c.gates
    · rw [if_pos last_,last_,Nat.sub_self];exact output_value c s j v m h
    · rw [if_neg last_]
      by_cases end_:n.eval v=c.gates+1
      · rw [if_pos end_,end_,Nat.add_sub_cancel_left]
        exact WitnessRows.slot_value _ _ _ _ (literal [false] v m) j
      · rw [if_neg end_,see_skip,List.getElem?_eq_none (by change 2≤n.eval v-c.gates;omega)];rfl

def sheet (s : Shape k) (r j : Term k):Slot k:=CompactOutput.branch r (.constant 0) (headingCell s.N s.w j)
  (CompactOutput.branch r (.constant 1) (headingCell s.N s.g j) (cells s (r.minus (.constant 2)) j))

theorem sheet_slot (c : Circuit (Fin w)) (s : Shape k) (r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known c s v m):
    (sheet s r j).see v m=((rows_ c)[r.eval v]?).bind (fun row=>row[j.eval v]?):=by
  obtain ⟨b,mem⟩:=h.memory_;have sz:=source_size c;rw [←h.size_] at sz
  let end_:=clauseCode w c.gates [(route w 0 (Code.address c.output),true)]
  have rows:(rows_ c)=head w::head c.gates::(packets w c.gates c.table 0++[end_,[false]]):=by
    simp only [rows_,List.cons_append,List.nil_append,end_]
  have headW:=heading_slot s.N s.w j v m _ mem (by rw [h.prim];omega)
  have headG:=heading_slot s.N s.g j v m _ mem (by rw [h.gates];omega)
  rw [h.prim] at headW;rw [h.gates] at headG
  rw [sheet,see_branch,see_branch,rows];simp only [Term.eval]
  cases hr:r.eval v with
  | zero=>exact headW
  | succ n=>
    cases n with
    | zero=>exact headG
    | succ n=>
      have id_:(r.minus (.constant 2)).eval v=n:=by change r.eval v-2=n;rw [hr];omega
      have tail_:=tail_slot c s (r.minus (.constant 2)) j v m h
      simpa only [id_] using tail_

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.sheet_slot

