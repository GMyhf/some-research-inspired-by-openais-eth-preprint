import Paper7.AlgebraPermissionExposedVerdictArray

/-! Nest fixed-cost row loops over adjacent blocks. Each child may
reuse higher scratch cells; every block already completed in the
same physical execution is retained. Zero-width blocks are allowed. -/
namespace Paper7.PermissionExposedBlockRun
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation.ResidueVerdict

def Provides (N a width:ℕ) (F:Family d) (v:Fin d→ℕ) (raw:ℤ→Bool) (bit:ℕ→Bool):Prop:=
  ∀m:ℤ→Bool,agree N m raw → let out:=rows 0 m (F.rows v)
    (∀i<width,out (a+i:ℕ)=bit i) ∧ agree a out m

theorem single (N a:ℕ) (b:Term d) (F:Family d) (v:Fin d→ℕ) (raw:ℤ→Bool) (bit:ℕ→Bool)
    (addr:b.eval v=a) (law:Works N F b v raw (bit 0)):Provides N a 1 F v raw bit:=by
  intro m old
  obtain ⟨value_,unchanged⟩:=law m old
  rw [addr] at value_ unchanged
  refine ⟨?_,unchanged⟩;intro i hi;have z:i=0:=by omega
  rwa [z,Nat.add_zero]

theorem across (N a w:ℕ) (count:Term d) (F:Family (d+1)) (v:Fin d→ℕ) (raw:ℤ→Bool) (bit:ℕ→Bool)
    (source:N≤a) (part:∀j<count.eval v,Provides N (a+j*w) w F (extend v j) raw (fun i=>bit (j*w+i))):
    Provides N a (count.eval v*w) (.each count F) v raw bit:=by
  intro m old
  let steps:=fun j:ℕ=>F.rows (extend v j)
  have go (t:ℕ) (ht:t≤count.eval v):
      let out:=rows 0 m ((List.range t).flatMap steps)
      (∀i<t*w,out (a+i:ℕ)=bit i) ∧ agree a out m:=by
    induction t with
    | zero=>exact ⟨fun i hi=>by simp at hi,fun _ _=>rfl⟩
    | succ t ih=>
      let s:=rows 0 m ((List.range t).flatMap steps)
      obtain ⟨prev,keep⟩:=ih (by omega)
      have intact:agree N s raw:=fun i hi=>(keep i (hi.trans_le source)).trans (old i hi)
      obtain ⟨next_,retained⟩:=part t (by omega) s intact
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
      constructor
      · intro i hi
        by_cases before:i<t*w
        · exact (retained _ (by omega)).trans (prev i before)
        · rw [Nat.succ_mul] at hi
          have small:i-t*w<w:=by omega
          have val_:=next_ (i-t*w) small
          dsimp only at val_
          have loc:a+t*w+(i-t*w)=a+i:=by omega
          rw [loc,show t*w+(i-t*w)=i by omega] at val_;exact val_
      · intro i hi;exact (retained i (by omega)).trans (keep i hi)
  exact go (count.eval v) le_rfl

#print axioms across
end Paper7.PermissionExposedBlockRun
