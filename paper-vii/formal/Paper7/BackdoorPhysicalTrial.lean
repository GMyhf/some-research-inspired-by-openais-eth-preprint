import Paper7.BackdoorPhysicalTrail

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
open Logic CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def start (l:Layout k):Family k:=lineWrite (l.N.plus (.constant 1)) l.live (eqBit (last k) (.constant 0))
theorem started (l:Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (n:ℕ) (size:l.N.eval v=n):
    let out:=rows 0 m ((start l).rows v);Register l v out (true,(∅:Support n)) ∧ agree (l.live.eval v) out m:=by
  let N:=l.N.plus (.constant 1);have sz:N.eval v=n+1:=congrArg (·+1) size
  obtain ⟨row_,pre⟩:=line_result N l.live (eqBit (last k) (.constant 0)) v m (fun j=>decide (j=0)) (by
    intro i _;simpa only [last_value,Term.eval] using equality (last k) (.constant 0) (extend v i) m (l.live.eval v))
  refine ⟨⟨?_,?_⟩,pre⟩
  · simpa only [Nat.add_zero,decide_true] using row_ 0 (by rw [sz];omega)
  · intro i hi;have h:=row_ (i+1) (by rw [sz];omega)
    have eq:l.live.eval v+1+i=l.live.eval v+(i+1):=by omega
    rw [eq];simpa only [Nat.add_one_ne_zero,decide_false,memAt,dif_pos hi,Finset.notMem_empty] using h

def check (l:Layout k):Formula k:=both (.bit l.live) (negative (has l.file))
def finish (l:Layout k):Family k:=.seq ((check l).source l.scratch) (gateTemplate l.scratch l.scratch l.live (fun x _=>x))
theorem finished (l:Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (L:Input n r) (A:Support n) (ds:List (Fin 3)) (s:State n)
    (fit:Fits l v L ds) (data_:DataBits l v m L A ds) (current:Register l v m s):
    let out:=rows 0 m ((finish l).rows v)
    Register l v out (endFlag L s,s.2) ∧ agree (l.live.eval v) out m:=by
  let D:=l.scratch.eval v;let l0:=l.live.eval v;let mid:=rows 0 m (((check l).source l.scratch).rows v)
  have free:=fit.free;have lo:l0<D:=by dsimp only [l0,D];omega
  have reads:=(Test.of_bit (bit_yields l.live v m lo current.live)).both (has_test (fit.read_ data_ current)).negative
  have computed:(check l).Yields v m D (endFlag L s):=reads.bit (by simp only [endFlag,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff])
  obtain ⟨wrote,pre⟩:=ResidueVerdict.formula D (check l) l.scratch v m computed.1 (le_refl _) m (fun _ _=>rfl)
  have set_ (j:ℕ):rows 0 mid ((gateTemplate l.scratch l.scratch l.live (fun x _=>x)).rows v) j=(if j=l0 then mid D else mid j):=CircuitBlocks.Feedback.Search.gateAt ..
  simp only [finish,Family.rows,rows_append];refine ⟨⟨?_,?_⟩,?_⟩
  · exact ((set_ l0).trans (if_pos rfl)).trans (wrote.trans computed.2)
  · intro i hi
    have where_:l0+1+i<D:=by change l.live.eval v+1+i<l.scratch.eval v;omega
    exact ((set_ _).trans (if_neg (by omega))).trans ((pre _ where_).trans (current.mask i hi))
  · intro j hi;exact ((set_ j).trans (if_neg (by change j<l0 at hi;omega))).trans (pre j (hi.trans lo))

def trial (l:Layout k):Family k:=.seq (start l) (.seq (follow l) (finish l))
def result (L:Input n r) (A:Support n) (ds:List (Fin 3)):State n:=
  let x:=steps L A ds (true,∅);(endFlag L x,x.2)
theorem result_option (L:Input n r) (A:Support n) (ds:List (Fin 3)):
    state (result L A ds)=output L (route L A (some ∅) ds):=by rw [result,last_state,route_state];rfl

theorem tried (l:Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (L:Input n r) (A:Support n) (ds:List (Fin 3))
    (fit:Fits l v L ds) (raw:DataBits l v m L A ds):
    let out:=rows 0 m ((trial l).rows v);Register l v out (result L A ds) ∧ agree (l.live.eval v) out m:=by
  let m1:=rows 0 m ((start l).rows v);let m2:=rows 0 m1 ((follow l).rows v)
  have init:=started l v m n fit.N
  have data1:=raw.keep fit init.2
  have mid:=followed l v m1 L A ds (true,∅) fit data1 init.1
  have stop:=finished l v m2 L A ds (steps L A ds (true,∅)) fit (data1.keep fit mid.2) mid.1
  simp only [trial,Family.rows,rows_append]
  exact ⟨stop.1,fun i hi=>(stop.2 i hi).trans ((mid.2 i hi).trans (init.2 i hi))⟩

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.tried
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.result_option
