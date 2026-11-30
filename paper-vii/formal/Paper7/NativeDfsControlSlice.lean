import Paper7.WordMultiTapeGeneralRows
import Paper7.NativeBinaryCopy

/-! An interpreter frame for internal DFS callees. One round advances
the real machine by one clock and copies its finite configuration back
into the same bank. Window size depends on touched space, independently
of the number of elapsed clocks. All earlier stack frames are retained. -/
namespace Paper7.NativeDfsControl.Slice
open WordSimulation.MultiTape UniformTableau BooleanTree CounterCode.Stmt.Emitter Interpreter Flat NativeBinary

def next (q k B:ℕ) (a W:Term h):Term h:=a.plus (rowSize q k B W)
def scratchAt (q k B:ℕ) (a W:Term h):Term h:=(next q k B a W).plus (cellCount q k B W)
def advance (M:Machine q k B) (a W:Term h):Family h:=
  (GeneralTableau.clockRows M a (.constant 0) W).compile (scratchAt q k B a W)
def round (M:Machine q k B) (a W:Term h):Family h:=
  .seq (advance M a W) (copyTemplate (cellCount q k B W) (next q k B a W) a)

theorem after_ (q k B:ℕ) (a W:Term h) (v:Fin h→ℕ):(next q k B a W).eval v=a.eval v+stride q k B (W.eval v):=by
  simp only [next,Term.plus,Term.eval,Bin.eval,row_size]

theorem live (M:Machine q k B) (a W:Term h) (v:Fin h→ℕ) (o:ℤ) (S:Config q k B) (m:ℤ→Bool)
    (data:content (a.eval v) (W.eval v) m o S) (vis:Visible o (W.eval v) S):
    let out:=rows 0 m ((advance M a W).rows v)
    (∀j:ℕ,j<a.eval v+count q k B (W.eval v) → out j=m j) ∧
      content ((next q k B a W).eval v) (W.eval v) out o (step M S):=by
  let A:=a.eval v;let N:=W.eval v;let c:=count q k B N;let D:=stride q k B N
  let x:=fun i:Fin A=>m i.val;let ref_:=model M S o x N;let F:=GeneralTableau.clockRows M a (.constant 0) W
  have raw:agree (A+c) m ref_:=by
    intro i hi;by_cases early:i<A
    · exact (indexed M S o x N (.inl ⟨i,early⟩)).symm
    · let ix:Fin c:=⟨i-A,by omega⟩;let col:Col q k B N:=(colCode q k B N).symm ix
      have ptr:loc A N col=i:=by rw [loc,show colCode q k B N col=ix from Equiv.apply_symm_apply ..];dsimp only [ix];omega
      have meaning:=col_model M S o x N 0 col
      simp only [rowBase,Nat.zero_mul,Nat.add_zero,run] at meaning
      change ref_ (loc A N col)=pin o S col at meaning
      rw [←ptr];exact (data col).trans meaning.symm
  have checks:=GeneralTableau.slice_correct M S x o 0 N a (.constant 0) W v rfl rfl rfl vis
  have order_: (F.tasks v).map Assignment.dst=List.range' (A+c) D:=by
    simpa only [F,Term.eval,rowBase,Nat.zero_mul,Nat.add_zero] using GeneralTableau.one_range M a (.constant 0) W v
  have size_:(F.tasks v).length=D:=by simpa only [List.length_map,List.length_range'] using congrArg List.length order_
  have cap:(scratchAt q k B a W).eval v=A+D+c:=by rw [scratchAt];change (next q k B a W).eval v+_=_;rw [after_,cell_count]
  have written:=fresh_memory F v (scratchAt q k B a W) m ref_ (A+c) (by rwa [size_]) (fun z hz=>(checks z hz).1)
    (fun z hz=>(checks z hz).2) raw (by rw [cap,size_];omega)
  refine ⟨fun j hj=>(written j (Nat.lt_of_lt_of_le (show j<A+c from hj) (Nat.le_add_right ..))).trans ((raw j hj).symm),?_⟩
  intro col
  have here:loc ((next q k B a W).eval v) N col<A+c+(F.tasks v).length:=by
    have upper:=col_lt ((next q k B a W).eval v) N col
    have nxt:(next q k B a W).eval v=A+D:=after_ ..
    omega
  apply (written _ here).trans
  have model_:=col_model M S o x N 1 col
  have at_:rowBase A 1 q k B N=(next q k B a W).eval v:=by rw [after_,rowBase,one_mul]
  rw [←at_];exact model_

theorem moved (M:Machine q k B) (a W:Term h) (v:Fin h→ℕ) (o:ℤ) (S:Config q k B) (m:ℤ→Bool)
    (data:content (a.eval v) (W.eval v) m o S) (vis:Visible o (W.eval v) S):
    let out:=rows 0 m ((round M a W).rows v)
    (∀j:ℕ,j<a.eval v → out j=m j) ∧ content (a.eval v) (W.eval v) out o (step M S):=by
  let A:=a.eval v;let N:=W.eval v;let n:=count q k B N;let b:=(next q k B a W).eval v
  let mid:=rows 0 m ((advance M a W).rows v)
  have result_:=live M a W v o S m data vis
  have sep:A+n≤b:=by change A+n≤(next q k B a W).eval v;rw [after_];unfold UniformTableau.stride;exact Nat.add_le_add_left (Nat.le_add_right _ _) A
  dsimp only;simp only [round,Family.rows,rows_append,copy_template,cell_count]
  let out:=rows 0 mid (copyRows n b A)
  have copied:view out A n=view mid b n:=copy_value n b A mid (Or.inr sep)
  refine ⟨fun j hj=>(copy_other n b A j mid (Or.inl hj)).trans (result_.1 j (hj.trans_le (Nat.le_add_right ..))),?_⟩
  intro col
  let i:=colCode q k B N col
  have get_:=congrArg (fun xs:List Bool=>xs[i.val]?) copied
  have lt:i.val<n:=i.isLt
  simp only [view_ofFn,List.getElem?_ofFn,dif_pos lt,Option.some.injEq] at get_
  exact get_.trans (result_.2 col)
end Paper7.NativeDfsControl.Slice
#print axioms Paper7.NativeDfsControl.Slice.moved
