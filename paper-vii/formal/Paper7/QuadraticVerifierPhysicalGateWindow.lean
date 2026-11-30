import Paper7.QuadraticVerifierPhysicalGateCapture
import Paper7.QuadraticVerifierPhysicalGateCheck
import Paper7.WordMultiTapeFamilyWindow

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def widthOf (D : Term k):=Relay.columns D
def countAt (t n : Term k):=Walsh.successor t |>.times (widthOf n)
def originAt (t n : Term k):=PairGrid.base (Walsh.successor t) (widthOf n) (Relay.plan n t)
def common (N : Term k):=countAt (Walsh.successor N) (N.plus N)
def savedAt (N : Term k):=Walsh.successor N
def flagAt (N : Term k):=(savedAt N).plus (Relay.twice (common N))
def region (N : Term k):=Walsh.successor (flagAt N)
def variablesOf (W T : Term k):=W.plus T
def equations (T : Term k):=Walsh.successor T
def positions (W T : Term k):=countAt (equations T) (variablesOf W T)
def origins (W T : Term k):=originAt (equations T) (variablesOf W T)
def clone (N W : Term k):Family k:=copyTemplate (N.minus (Walsh.successor W)) (Walsh.successor W) (region N)
def placed (N W G T B : Term k):Family k:=Family.Window.place (work W G T B) Term.var (region N)
def harvest (N W G T B : Term k):Family k:=.seq (clone N W) (.seq (placed N W G T B)
  (capture (common N) (positions W T) ((region N).plus (origins W T)) (savedAt N)))

theorem counts (t n : Term k) (v : Fin k→ℕ):(countAt t n).eval v=(t.eval v+1)*((polyCells (n.eval v)+3)*2):=by
  simp only [countAt,widthOf,Walsh.successor,Term.times_value,Relay.columns,Relay.twice,Term.plus,Term.eval,Bin.eval,width_value,Nat.mul_two]
theorem enough (N W T : Term k) (v : Fin k→ℕ) (wle : W.eval v≤N.eval v) (tle : T.eval v≤N.eval v):
    (positions W T).eval v≤(common N).eval v:=by
  unfold positions common;rw [counts,counts]
  apply Nat.mul_le_mul
  · change T.eval v+1+1≤N.eval v+1+1;omega
  · apply Nat.mul_le_mul_right;apply Nat.add_le_add_right;apply Layout.monotone
    change W.eval v+T.eval v≤N.eval v+N.eval v;omega
theorem bounds (N : Term k) (v : Fin k→ℕ):
    (savedAt N).eval v=N.eval v+1 ∧ (flagAt N).eval v=(savedAt N).eval v+2*(common N).eval v ∧
    (region N).eval v=(flagAt N).eval v+1:=by
  refine ⟨rfl,?_,rfl⟩;change _+((common N).eval v+(common N).eval v)=_;rw [Nat.two_mul]

theorem listed_length (s : Source w g):(listedFile s).length=w+1+s.spelling.length:=by
  simp only [listedFile,Source.spelling,List.length_append,Fields.unary,List.length_replicate,List.length_singleton]
theorem listed_bits (s : Source w g) (m : ℤ→Bool) (old : agree s.prefix_ m (memory (listedFile s))):
    view m (w+1) s.spelling.length=s.spelling:=by
  have full_:view m 0 (listedFile s).length=listedFile s:=(view_stable _ _ _ _ _ old (by simp [Source.prefix_])).trans (memory_view _)
  have cut:=view_split m 0 (Fields.unary w) s.spelling full_
  simpa only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton,Nat.zero_add] using cut.2

theorem standardized (s : Source w g) (m : ℤ→Bool) (at_ : ℕ) (as_ : view m at_ s.spelling.length=s.spelling):
    agree s.spelling.length (ResiduePlacement.suffix at_ m) (memory s.spelling):=by
  intro i hi
  have val_:=paired_views m (memory s.spelling) at_ 0 _ (as_.trans (memory_view _).symm) i hi
  simpa only [ResiduePlacement.suffix,Nat.cast_add,Nat.zero_add] using val_
theorem window_args (v : Fin k→ℕ):Family.Window.args Term.var v=v:=rfl

theorem actual_window (N W G T B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (dim : s.Named (W.eval v) (G.eval v) (T.eval v) (B.eval v)) (sz : N.eval v=s.prefix_) (old : agree s.prefix_ m (memory (listedFile s))):
    let out:=rows 0 m ((harvest N W G T B).rows v)
    textAt out ((savedAt N).eval v) ((common N).eval v)=s.records ∧ agree (N.eval v) out m:=by
  obtain ⟨w_,g_,t_,b_⟩:=dim;let base:=region N;let pos:=savedAt N;let cap:=common N
  let X:=work W G T B
  let m1:=rows 0 m ((clone N W).rows v);let src:=ResiduePlacement.suffix (base.eval v) m1
  let m2:=rows 0 m1 ((placed N W G T B).rows v)
  have origin:=bounds N v
  have len:N.eval v=W.eval v+1+s.spelling.length:=sz.trans (w_ ▸ listed_length s)
  have rawlen:(N.minus (Walsh.successor W)).eval v=s.spelling.length:=by change N.eval v-(W.eval v+1)=_;omega
  have left:N.eval v≤base.eval v:=by change N.eval v≤(region N).eval v;omega
  have first_:(Walsh.successor W).eval v=W.eval v+1:=rfl
  have copied:view m1 (base.eval v) s.spelling.length=s.spelling:=by
    change view (rows 0 m ((copyTemplate _ _ _).rows v)) _ _=_
    rw [copy_template,rawlen,first_]
    exact (copy_value _ _ _ _ (Or.inl (by omega))).trans (w_ ▸ listed_bits s m old)
  have gen:=original_rows W G T B v src s w_ g_ t_ b_ (standardized s m1 _ copied)
  change FamilyFile.result X (selectionAt (positions W T) (origins W T)) v src=s.records at gen
  rw [select_read] at gen
  have em:=Family.Window.run_exact X Term.var base v m1 src (fun i=>by simp only [src,ResiduePlacement.suffix,Nat.cast_add])
  rw [window_args] at em
  have placed_:textAt m2 (base.eval v+(origins W T).eval v) ((positions W T).eval v)=s.records:=by
    rw [←gen];apply text_equal;intro i _
    unfold item;have p0:=em.1 ((origins W T).eval v+i*2);have p1:=em.1 ((origins W T).eval v+i*2+1)
    change m2 _=_ at p0 p1
    simp only [←Nat.add_assoc] at p0 p1
    rw [p0,p1]
  have size:(positions W T).eval v≤cap.eval v:=enough N W T v (by omega) (by
    have room:=SelectedIndex.count_le s.cut;have big:=(width_bound s).2
    omega)
  have spend:=captured cap (positions W T) (base.plus (origins W T)) pos v m2 size (by
    change (savedAt N).eval v+2*(common N).eval v≤(region N).eval v+(origins W T).eval v;omega)
  change (textAt (rows 0 m ((Family.seq (clone N W) (.seq (placed N W G T B) (capture cap (positions W T) (base.plus (origins W T)) pos))).rows v)) _ _=_) ∧ agree _ (rows 0 m ((Family.seq (clone N W) (.seq (placed N W G T B) (capture cap (positions W T) (base.plus (origins W T)) pos))).rows v)) _
  simp only [Family.rows,rows_append]
  refine ⟨spend.1.trans placed_,?_⟩;intro i hi
  have p1:m1 i=m i:=by change rows 0 m ((copyTemplate _ _ _).rows v) i=m i;rw [copy_template];exact copy_other _ _ _ _ _ (Or.inl (hi.trans_le left))
  exact (spend.2 i (by change i<(savedAt N).eval v;omega)).trans ((em.2 i (hi.trans_le left)).trans p1)

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.actual_window
