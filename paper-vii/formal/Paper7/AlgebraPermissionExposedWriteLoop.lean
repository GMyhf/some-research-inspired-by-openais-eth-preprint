import Paper7.AlgebraPermissionExposedWriting

/-! A fixed family loop serializes a list of adjacent, possibly
variable-length records. Each later record still sees the immutable
prefix of the actual original source. -/
namespace Paper7.PermissionExposedWriteLoop
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree NativeBinary PermissionExposedWriting

def tape (blocks:ℕ→List Bool) (n:ℕ):=(List.range n).flatMap blocks
theorem extend_ (blocks:ℕ→List Bool) (n:ℕ):tape blocks (n+1)=tape blocks n++blocks n:=by
  simp only [tape,List.range_succ,List.flatMap_append,List.flatMap_singleton]
theorem mono (blocks:ℕ→List Bool):Monotone (fun n=>(tape blocks n).length):=by
  apply monotone_nat_of_le_succ;intro j;rw [extend_,List.length_append];omega

theorem printed (n:Term d) (body:Family (d+1)) (v:Fin d→ℕ) (m:ℤ→Bool) (N a cap:ℕ) (blocks:ℕ→List Bool)
    (source:N≤a) (room:a+(tape blocks (n.eval v)).length≤cap)
    (step_:∀j<n.eval v,∀s:ℤ→Bool,agree N s m →
        Writes cap (a+(tape blocks j).length) (blocks j) s (rows 0 s (body.rows (extend v j)))):
    Writes cap a (tape blocks (n.eval v)) m (rows 0 m ((Family.each n body).rows v)):=by
  have bound (j:ℕ) (lim:j≤n.eval v):a+(tape blocks j).length≤cap:=(Nat.add_le_add_left (mono blocks lim) a).trans room
  have fold (j:ℕ) (lim:j≤n.eval v):Writes cap a (tape blocks j) m
      (rows 0 m ((List.range j).flatMap (fun i=>body.rows (extend v i)))):=by
    induction j with
    | zero=>exact empty cap a m
    | succ j ih=>
      let s:=rows 0 m ((List.range j).flatMap (fun i=>body.rows (extend v i)))
      have prior:=ih (by omega);change Writes cap a (tape blocks j) m s at prior
      have safe:agree N s m:=fun i hi=>prior.2 i (by omega) (Or.inl (hi.trans_le source))
      have yes:=step_ j (by omega) s safe
      rw [extend_,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
      exact PermissionExposedWriting.append cap a _ _ m s _ (bound j (by omega)) prior yes
  exact fold (n.eval v) le_rfl

#print axioms printed
end Paper7.PermissionExposedWriteLoop
