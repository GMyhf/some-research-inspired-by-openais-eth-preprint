import Paper7.CircuitBlocksLocalTape
import Paper7.QuadraticVerifierPhysicalStreamCount

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def engine:Family 6:=iteration (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def knobs (w g b B j h:ℕ):Fin 6→ℕ:=![w,g,b,B,j,h]
def engine2:=PackedReplay.reduced engine

theorem small_parameters (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool)
    (labels:b≤w+g):let N:=(query O p j o Y).length;∀i,knobs w g b (Code.width w g) j.val (hidden O p j) i<N+1:=by
  let B:=Code.width w g;have room:b≤2^Code.width w g:=by have:=Code.room w g;omega
  have len:=(source_shape O p o room).2.2.2
  have q:(query O p j o Y).length=(sourceFile O p o).length+(B+arity O p j):=by
    simp only [query,List.length_append,Code.field_length,List.length_ofFn,B]
  have nz:0<B:=Nat.succ_pos _
  have bound:w+g≤(w+g)*B:=Nat.le_mul_of_pos_right _ nz
  have h:hidden O p j≤w:=Ordinal.bound _ _;have ji:=j.isLt
  change (sourceFile O p o).length=bytes w g+(w+g)*B at len
  dsimp only;intro i;fin_cases i
  · change w<_ ;omega
  · change g<_ ;omega
  · change b<_ ;omega
  · change B<_ ;omega
  · change j.val<_ ;omega
  · change hidden O p j<_ ;omega

theorem loop (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool)
    (labels:b≤w+g):
    let h:=hidden O p j;let Q:=query O p j o Y;let v:=knobs w g b (Code.width w g) j.val h
    let B:=Q.length+1;let args:=PackedReplay.pairValues B (PackedReplay.code B 6 v);let m0:=memory (seed w Q)
    let mem:=Replay.iterateRows (engine2.rows args) m0
    (∀i,i≤2^h→Live (board O p o) h (tally O p j o Y i) i (mem i) m0) ∧
    (∀i,i<2^h→mem (i+1) 0=decide (i+1=2^h)):=by
  let h:=hidden O p j;let Q:=query O p j o Y;let v:=knobs w g b (Code.width w g) j.val h
  let B:=Q.length+1;let args:=PackedReplay.pairValues B (PackedReplay.code B 6 v);let m0:=memory (seed w Q)
  let mem:=Replay.iterateRows (engine2.rows args) m0
  have set_:Supplied (board O p o) O p j o Y m0:=initial O p j o Y
  have room:b≤2^Code.width w g:=by have:=Code.room w g;omega
  have rs:engine2.rows args=engine.rows v:=PackedReplay.reduced_rows engine B v (small_parameters O p j o Y labels)
  have step_ (i:ℕ) (small:i<2^h) (live:Live (board O p o) h (tally O p j o Y i) i (mem i) m0):
      mem (i+1) 0=decide (i+1=2^h) ∧ Live (board O p o) h (tally O p j o Y (i+1)) (i+1) (mem (i+1)) m0:=by
    change rows 0 (mem i) (engine2.rows args) 0=_ ∧ Live _ _ _ _ (rows 0 (mem i) (engine2.rows args)) _
    rw [rs];exact repeat_step (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) v (mem i) m0 O p j o Y i small
      rfl rfl rfl rfl rfl rfl room set_.native_ set_.ports live
  have all_ (i:ℕ) (small:i≤2^h):Live (board O p o) h (tally O p j o Y i) i (mem i) m0:=by
    induction i with
    | zero=>exact set_.live
    | succ i ih=>exact (step_ i (by omega) (ih (by omega))).2
  exact ⟨all_,fun i small=>(step_ i small (all_ i small.le)).1⟩

theorem replayed:∃C e:ℕ,∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool),b≤w+g→
    let h:=hidden O p j;let Q:=query O p j o Y;let B:=Q.length+1;let L:=w+1
    let v:=knobs w g b (Code.width w g) j.val h;let args:=PackedReplay.pairValues B (PackedReplay.code B 6 v)
    ∃t,t≤2^h*(C*B^e) ∧ Stream.CountRun engine2 args (memory (seed w Q)) t (C*B^e) 1 (L+1+L)
      (Exported.word (BitStream.low L (tally O p j o Y (2^h)) [])):=by
  obtain ⟨K,d,machine⟩:=Replay.uniform engine2
  refine ⟨2*(K*2^d),6*d,?_⟩;intro w g b O p j o Y labels
  let h:=hidden O p j;let Q:=query O p j o Y;let B:=Q.length+1;let L:=w+1;let v:=knobs w g b (Code.width w g) j.val h
  let args:=PackedReplay.pairValues B (PackedReplay.code B 6 v);let m0:=memory (seed w Q);let n:=2^h;let last:=n-1
  have nz:0<n:=pow_pos (by decide) _;have stop_:last+1=n:=by dsimp only [last];omega
  have positive:0<B:=Nat.zero_lt_succ _
  have slots:∀i,v i<B:=small_parameters O p j o Y labels
  have cb:=PackedReplay.code_bound B positive 6 v slots
  have b6:B≤B^6:=by calc B=B^1:=by simp
                          _≤B^6:=Nat.pow_le_pow_right positive (by decide)
  have caps:∀i,args i≤B^6:=by intro i;fin_cases i;exact b6;exact cb.le
  obtain ⟨invariant,flag⟩:=loop O p j o Y labels
  have more:∀i<last,Replay.iterateRows (engine2.rows args) m0 (i+1) 0=false:=by
    intro i hi;rw [flag i (by change i<n;omega)];exact decide_eq_false (by change i+1≠n;omega)
  have end_:Replay.iterateRows (engine2.rows args) m0 (last+1) 0=true:=by
    rw [flag last (by change last<n;omega)];exact decide_eq_true stop_
  obtain ⟨t,fee,outcome⟩:=machine args (B^6) caps last m0 (initial O p j o Y).stopped more end_
  have ans:=exported O p j o Y (tally O p j o Y n) n _ (invariant n le_rfl)
  rw [stop_] at outcome
  have actual:=Stream.from_replay engine2 args m0 t _ 1 (L+1+L) _ _ outcome ans
  have nz6:0<B^6:=pow_pos positive _
  have upper:K*(B^6+1)^d≤(K*2^d)*B^(6*d):=by
    calc
      _≤K*(2*B^6)^d:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
      _=_:=by rw [mul_pow,←pow_mul,Nat.mul_assoc]
  have clock:t≤n*((2*(K*2^d))*B^(6*d)):=by
    calc
      t≤(last+2)*(K*(B^6+1)^d):=fee
      _≤(n*2)*((K*2^d)*B^(6*d)):=Nat.mul_le_mul (by omega) upper
      _=_:=by ring
  exact ⟨t,clock,Stream.widen _ _ _ _ _ _ _ _ _ (upper.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<2)))) actual⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.replayed

