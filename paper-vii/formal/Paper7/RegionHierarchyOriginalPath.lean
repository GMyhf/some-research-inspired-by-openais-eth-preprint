import Paper7.RegionHierarchyPhysicalFrames

namespace Paper7.RegionHierarchy
open WordSimulation.MultiTape ReductionCalls

/-- Original D4a under the local transition contract. All-time head bounds
refer to the same execution that computes the original typed regional value. -/
theorem Housing.original_path {D:Diagram n} {a:Fin n→ℕ} {P:Code D a S} {M:Machine q k B} (H:Housing P M C)
    (U:ℕ) (c:ℝ) (edges deg height:Fin n→ℕ) (large:2≤U) (card:n≤U) (positive:0≤c)
    (base:∀v x,(P.own v x:ℝ)≤(2:ℝ)^sourceToll U c edges deg v*(1+(2:ℝ)^height v))
    (calls:∀v x,((queries P.answer (P.body v x)).length:ℝ)≤(2:ℝ)^sourceToll U c edges deg v)
    (d:ℕ) (frame:∀v x,H.frame v x≤U^d) (linked:∀v x c,H.Linked v x c (P.body v x))
    (specified:(v:Fin n)→Interface a v→List Bool) (law:∀v x,result (fun q:Request D a v=>specified q.dst q.bits) (P.body v x)=specified v x)
    (readout:Config q k B→List Bool) (v:Fin n) (x:Interface a v) (ctx:C) (start_:H.base ctx=0)
    (output:readout (H.end_ v x ctx)=result P.answer (P.body v x)) (stop:M.table[code (read (H.end_ v x ctx))]=none):
    ∃t:ℕ,∃e xs,Prefix D v e xs ∧ xs.length≤U ∧
      (t:ℝ)≤(2:ℝ)^((height e:ℝ)+c*(xs.map (fun i=>CircuitBlocks.fee (edges i) (deg i))).sum+(c+3)*xs.length*Real.logb 2 U) ∧
      (∀clock≤t,Inside (U^(d+1)) (WordSimulation.MultiTape.run M (H.start_ v x ctx) clock)) ∧
      M.table[code (read (WordSimulation.MultiTape.run M (H.start_ v x ctx) t))]=none ∧
      readout (WordSimulation.MultiTape.run M (H.start_ v x ctx) t)=specified v x:=by
  obtain ⟨e,xs,path,len,fee⟩:=P.original_rate U c edges deg height large positive base calls v x
  have executed:=H.run linked v x ctx
  have space_:H.base ctx+P.space H.frame v x≤U^(d+1):=by
    rw [start_,Nat.zero_add,pow_succ,Nat.mul_comm]
    exact (P.stack_bound H.frame (U^d) frame v x).trans (Nat.mul_le_mul_right _ (v.isLt.trans_le card))
  have all_:=(executed.weaken space_).all_
  refine ⟨_,e,xs,path,len.trans card,fee,all_,?_,?_⟩
  · rw [executed.final_];exact stop
  · rw [executed.final_,output,←P.formula,P.correct specified law]

end Paper7.RegionHierarchy
#print axioms Paper7.RegionHierarchy.Housing.original_path

