import Paper7.MainUniformSparseTerminal

/-! Reconstruct a complete ragged clause record from its digit code. The
sentinel emits zero records. Every real literal retains its original
variable index and sign, and the emitted count is the actual slot count. -/
noncomputable section
namespace Paper7.MainUniform.SparseTerminal
open MainSparse SparseCodes SparseLogic SparseBits NativeDfsControl NativeDfsControl.Files Numbers SumDispatch
open CnfSource ClausePrefix
def naturalLiteral (d:ℕ):Word:=pair (tally (d/2)) [decide (d%2=1)]
theorem name_literal {n:ℕ} (l:Lit (Fin n)):naturalLiteral (names n l).val=Raw.signed l:=by
  rcases l with ⟨v,b⟩;cases b
  · change pair (tally ((0+2*v.val)/2)) [decide ((0+2*v.val)%2=1)]=pair (tally v.val) [false];simp
  · change pair (tally ((1+2*v.val)/2)) [decide ((1+2*v.val)%2=1)]=pair (tally v.val) [true]
    rw [show (1+2*v.val)/2=v.val by omega,show (1+2*v.val)%2=1 by omega];rfl
theorem rawRecord {n:ℕ} (i:Fin (n*2+1)):
    (if i.val<n*2 then Records.box (naturalLiteral i.val) else [])=(option i).elim [] (fun l=>Records.box (Raw.signed l)):=by
  by_cases h:i.val<n*2
  · simp only [option,dif_pos h,if_pos h,Option.elim_some]
    let v:Fin (n*2):=⟨i.val,h⟩
    have eq_:=name_literal ((names n).symm v);rw [Equiv.apply_symm_apply] at eq_
    exact congrArg Records.box eq_
  · simp [option,h]
theorem counted {A:Type} (xs:List (Option A)):
    (xs.map (fun o=>if o.isSome then [true] else [])).flatten=tally (xs.filterMap id).length:=by
  induction xs with
  | nil=>rfl
  | cons v vs ih=>cases v <;>simp [ih,tally,List.replicate_succ]
theorem serialized {A:Type} (f:A→Word) (xs:List (Option A)):
    (xs.map (fun o=>o.elim [] (fun l=>Records.box (f l)))).flatten=Records.serial ((xs.filterMap id).map f):=by
  induction xs with
  | nil=>rfl
  | cons v vs ih=>
    cases v with
    | none=>exact ih
    | some l=>
      change Records.box (f l)++_=Records.serial (f l::(vs.filterMap id).map f)
      rw [ih];rfl
variable {α:Type} {s:α→Word} {n:α→ℕ} {k:ℕ}
set_option maxHeartbeats 900000 in
theorem printed (nv:N s n) (c:(x:α)→Code (n x) k) (ix:N s (fun x=>(c x).val)):Computes s (fun x=>Input.clause (literals (c x))):=by
  let row:=key s (n:=fun _=>k);let d:=fun v:Item (fun _:α=>k)=>digit (c v.1) v.2
  have de:N row (fun z=>(d z).val):=digit_ (k:=k) (n:=fun z:Item (fun _:α=>k)=>n z.1) (earlierN (n:=fun _:α=>k) nv) (fun z=>c z.1) (earlierN ix) (fun z=>z.2) (ordinal s (fun _:α=>k))
  have good:=lt_ de (mul (earlierN nv) (const row 2))
  have literal:Computes row (fun z=>naturalLiteral (d z).val):= (quot de (const row 2) (fun _=>Nat.zero_lt_two)).both (equals (rem_ de (const row 2) (fun _=>Nat.zero_lt_two)) (const row 1))
  have counted_:Computes row (fun z=>if (option (d z)).isSome then [true] else []):=by
    apply (Loops.choose good (constant row [true]).computes (constant row []).computes).congr
    intro z;dsimp only;by_cases h:(d z).val<n z.1*2 <;>simp [h,option]
  have sector:Computes row (fun z=>(option (d z)).elim [] (fun l=>Records.box (Raw.signed l))):=by
    apply (Loops.choose good (Records.box_ literal) (constant row []).computes).congr
    intro z;simpa only [decide_eq_true_eq,Function.comp_apply] using rawRecord (d z)
  have len:=Records.joined_ s (fun _=>k) (fun x j=>if (option (digit (c x) j)).isSome then [true] else []) (const s k) counted_
  have body:=Records.joined_ s (fun _=>k) (fun x j=>(option (digit (c x) j)).elim [] (fun l=>Records.box (Raw.signed l))) (const s k) sector
  apply (len.both body).congr;intro x
  let ls:=List.ofFn (fun j=>option (digit (c x) j))
  change pair _ _=pair (tally (ls.filterMap id).length) (Records.serial ((ls.filterMap id).map Raw.signed))
  rw [←counted,←serialized];simp only [ls,List.map_ofFn,Function.comp_def]
end Paper7.MainUniform.SparseTerminal
#print axioms Paper7.MainUniform.SparseTerminal.printed
