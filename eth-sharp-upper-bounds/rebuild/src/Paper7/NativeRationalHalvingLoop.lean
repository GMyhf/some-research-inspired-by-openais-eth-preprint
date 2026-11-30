import Paper7.NativeRationalHalvingStage

namespace Paper7.NativeRationalHalving
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def body (w a d:Term h):Family (h+1):=stage w.up a.up d.up
def loop (w a d N:Term h):Family h:=.each N (body w a d)
def rows_ (w a d:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(body w a d).rows (extend v i))

theorem iterated (w a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (z:ℕ×ℕ)
    (positive:0<w.eval v) (first:z.1<2^w.eval v) (second:z.2<2^w.eval v)
    (fit:a.eval v+2*w.eval v≤d.eval v)
    (raw:view m (a.eval v) (2*w.eval v)=bits (w.eval v) z) (j:ℕ):
    let out:=rows 0 m (rows_ w a d v j)
    (∀i:ℕ,i<a.eval v → out i=m i) ∧
      view out (a.eval v) (2*w.eval v)=bits (w.eval v) ((step^[j]) z):=by
  induction j with
  | zero=>exact ⟨fun _ _=>rfl,raw⟩
  | succ j ih=>
    let now:=rows 0 m (rows_ w a d v j)
    have size_:=iterated_bound j z
    have run_:=stage_value w.up a.up d.up (extend v j) now
    repeat rw [Term.lifted] at run_
    have hit:=run_ ((step^[j]) z) positive (size_.1.trans_lt first) (size_.2.trans_lt second) fit ih.2
    have next:rows_ w a d v (j+1)=rows_ w a d v j++(body w a d).rows (extend v j):=by
      simp only [rows_,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [next,rows_append,Function.iterate_succ_apply']
    exact ⟨fun i hi=>(hit.1 i hi).trans (ih.1 i hi),hit.2⟩

def prepare (b w src a:Term h):Family h:=
  .seq (copyTemplate w src a) (NativeRadixEvaluate.powerWord b w (a.plus w))
def program (b w src a d:Term h):Family h:=.seq (prepare b w src a) (loop w a d b)

theorem initialized (b w src a:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (D:ℕ)
    (fit:src.eval v+w.eval v≤a.eval v)
    (raw:view m (src.eval v) (w.eval v)=BitStream.low (w.eval v) D []):
    let out:=rows 0 m ((prepare b w src a).rows v)
    (∀i:ℕ,i<a.eval v → out i=m i) ∧
      view out (a.eval v) (2*w.eval v)=bits (w.eval v) (D,2^b.eval v):=by
  let one:=rows 0 m (copyRows (w.eval v) (src.eval v) (a.eval v))
  have copied:view one (a.eval v) (w.eval v)=BitStream.low (w.eval v) D []:=
    (copy_value _ _ _ m (Or.inl fit)).trans raw
  have power:=NativeRadixEvaluate.power_written b w (a.plus w) v one
  have preserved:view (rows 0 one ((NativeRadixEvaluate.powerWord b w (a.plus w)).rows v))
      (a.eval v) (w.eval v)=BitStream.low (w.eval v) D []:=
    (below_view one _ (a.eval v+w.eval v) _ _ power.2 le_rfl).trans copied
  simp only [prepare,Family.rows,rows_append,copy_template]
  refine ⟨fun i hi=>(power.2 i (by change i<a.eval v+w.eval v;omega)).trans (copy_other _ _ _ _ m (Or.inl hi)),?_⟩
  rw [two_mul,view_append,preserved]
  exact congrArg (fun xs:List Bool=>BitStream.low (w.eval v) D []++xs) power.1

theorem factored (b w src a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (D:ℕ)
    (positive:0<D) (height:D≤2^b.eval v) (wide:b.eval v<w.eval v)
    (fit:src.eval v+w.eval v≤a.eval v) (work:a.eval v+2*w.eval v≤d.eval v)
    (raw:view m (src.eval v) (w.eval v)=BitStream.low (w.eval v) D []):
    let out:=rows 0 m ((program b w src a d).rows v)
    (∀i:ℕ,i<a.eval v → out i=m i) ∧
      ∃t o,t≤b.eval v ∧ Odd o ∧ D=2^t*o ∧
        view out (a.eval v) (2*w.eval v)=bits (w.eval v) (o,2^(b.eval v-t)):=by
  let start:=rows 0 m ((prepare b w src a).rows v)
  have init:=initialized b w src a v m D fit raw
  have small:2^b.eval v<2^w.eval v:=Nat.pow_lt_pow_right (by decide) wide
  have core:=iterated w a d v start (D,2^b.eval v) (by omega) (height.trans_lt small) small work init.2 (b.eval v)
  obtain ⟨t,o,within,odd_,eq_,value⟩:=original (b.eval v) D positive height
  rw [value] at core
  simp only [program,Family.rows,rows_append,loop]
  exact ⟨fun i hi=>(core.1 i hi).trans (init.1 i hi),t,o,within,odd_,eq_,core.2⟩

end Paper7.NativeRationalHalving
#print axioms Paper7.NativeRationalHalving.factored
