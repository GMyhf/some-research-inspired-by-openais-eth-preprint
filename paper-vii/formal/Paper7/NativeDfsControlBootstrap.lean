import Paper7.NativeDfsControlInput
import Paper7.NativeGuardLive

/-! A fresh-call flag installs the raw input once. On every following
pulse the working configuration is retained in place, including
control, heads, on-tape bytes and the caller's earlier pages. -/
namespace Paper7.NativeDfsControl.Slice
open WordSimulation.MultiTape UniformTableau CounterCode.Stmt.Emitter Interpreter Flat
open ReductionLanguages NativeBinary

def frameStart (a n:Term h):Term h:=a.plus n
def frameEnd (q k:ℕ) (a n R:Term h):Term h:=
  (frameStart a n).plus (cellCount q k 2 (window (.constant 0) R))
def prepareCall (D:Decider) (src a n R:Term h):Family h:=
  .seq (NativeGuardLive.code (placedSeed D src a n R) (.constant 1) (frameEnd D.q D.k a n R))
    (gateTemplate (.constant 1) (.constant 1) (.constant 1) (fun _ _=>false))

theorem flagged (m:ℤ→Bool) (j:ℕ):rows 0 m ((gateTemplate (.constant 1) (.constant 1) (.constant 1)
    (fun _ _=>false)).rows (v:Fin h→ℕ)) j=if j=1 then false else m j:=by
  change writeRow 0 m (gate 1 1 1 (fun _ _=>false)) j=_
  rw [gate_value];simp only [Nat.cast_inj]

theorem prepared (D:Decider) (src a n R:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (C:Config D.q D.k 2)
    (reserved:1<a.eval v)
    (initial_:m 1=true→∃x:Fin (n.eval v)→Bool,src.eval v+n.eval v≤a.eval v ∧
      (∀i:Fin (n.eval v),m (src.eval v+i.val:ℕ)=x i) ∧ C=D.initial ⟨n.eval v,x⟩)
    (continuing:m 1=false→content ((frameStart a n).eval v) ((window (.constant 0) R).eval v) m (-(R.eval v:ℤ)) C):
    let out:=rows 0 m ((prepareCall D src a n R).rows v)
    out 1=false ∧ content ((frameStart a n).eval v) ((window (.constant 0) R).eval v) out (-(R.eval v:ℤ)) C ∧
    ∀j:ℕ,j<a.eval v → j≠1 → out j=m j:=by
  let top:=frameEnd D.q D.k a n R;let F:=placedSeed D src a n R;let A:=a.eval v;let B:=(frameStart a n).eval v
  let W:=(window (.constant 0) R).eval v;let mid:=rows 0 m ((NativeGuardLive.code F (.constant 1) top).rows v)
  have endpoint:top.eval v=B+count D.q D.k 2 W:=by change B+(cellCount D.q D.k 2 _).eval v=_;rw [cell_count]
  have ab:A≤B:=Nat.le_add_right ..
  have all_ (j:ℕ) (hj:j≤top.eval v):mid j=if m 1 then rows 0 m (F.rows v) j else m j:=
    NativeGuardLive.value F (.constant 1) top v m j hj
  have pre (j:ℕ) (hj:j<A):mid j=m j:=by
    have true_:=all_ j (by rw [endpoint];omega)
    by_cases eq_:m 1=true
    · obtain ⟨x,free,raw,_⟩:=initial_ eq_
      exact (true_.trans (if_pos eq_)).trans ((placed_seed D src a n R v m x free raw).1 j hj)
    · exact true_.trans (if_neg eq_)
  have contents:content B W mid (-(R.eval v:ℤ)) C:=by
    intro c;have sz:=col_lt B W c
    have at_:=all_ (loc B W c) (sz.le.trans endpoint.symm.le)
    by_cases eq_:m 1=true
    · obtain ⟨x,free,raw,rfl⟩:=initial_ eq_
      exact (at_.trans (if_pos eq_)).trans ((placed_seed D src a n R v m x free raw).2 c)
    · exact (at_.trans (if_neg eq_)).trans (continuing (Bool.eq_false_iff.mpr eq_) c)
  dsimp only;simp only [prepareCall,Family.rows,rows_append]
  refine ⟨(flagged mid 1 (v:=v)).trans (if_pos rfl),fun c=>?_,fun j hj neq=>(flagged mid j (v:=v)).trans ((if_neg neq).trans (pre j hj))⟩
  have ub:B≤loc B W c:=Nat.le_add_right .. 
  exact (flagged mid (loc B W c) (v:=v)).trans ((if_neg (show loc B W c≠1 from by omega)).trans (contents c))
end Paper7.NativeDfsControl.Slice
#print axioms Paper7.NativeDfsControl.Slice.prepared
