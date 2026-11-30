import Paper7.WordMultiTapeEmitterScope

/-! Ascending bounded loops compile to unit-speed unary head motion.
Every loop test, input copy, index increment and final rewind contributes
to the polynomial time expression. The body is physically installed once. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def parts (B : Printer Z (k+1)) (v : Fin k→ℕ) (n : ℕ):=(List.range n).flatMap (fun j=>B.text (extend v j))

def more (B : Printer Z (k+1)) (p : Fin k→Fin K) (w : Space K (3+B.scratch)) : Stmt Z K:=
  .seq (B.stmt (names p w) (inner w)) (.seq (.inc (indexPos w)) (.dec (countPos w)))

def loopStmt (b : Fin k) (B : Printer Z (k+1)) (p : Fin k→Fin K) (w : Space K (3+B.scratch)) : Stmt Z K:=
  .seq (copyAdd (p b) (countPos w) (tempPos w)) (.seq (.loop (countPos w) (more B p w)) (clear (indexPos w)))

def loopFee (f : Fee):Fee:=.add (.add (.mul (.fixed 9) .input) (.fixed 4)) (.mul (.add (.fixed 3) f) .input)

theorem start_count (s : Store Z K) (w : Space K (3+d)) (p : Fin k→Fin K) (b : Fin k) (before : Before p w) (clean : Clear s w) :
    Does (copyAdd (p b) (countPos w) (tempPos w)) s (7*s.reg (p b)+2) (frame s w (s.reg (p b)) 0 []):=by
  have c : s.reg (countPos w)=0:=clean ⟨0,by omega⟩
  have q : s.reg (tempPos w)=0:=clean ⟨2,by omega⟩
  have real:=copied s (p b) (countPos w) (tempPos w) (Below before b _) (Below before b _) (separate w).2.1 q
  rw [c,Nat.zero_add] at real
  have off : frame s w 0 0 []=s:=by simpa [write] using frame_zero s w [] clean
  rw [←frame_set_count s w 0 0 (s.reg (p b)) [],off]
  exact real

theorem shifted (s : Store Z K) (w : Space K (3+d)) (j u : ℕ) (os : List Z) :
    Does (.seq (.inc (indexPos w)) (.dec (countPos w))) (frame s w (u+1) j os) 2 (frame s w u (j+1) os):=by
  let S:=frame s w (u+1) j os
  let T:=frame s w (u+1) (j+1) os
  have inc_ : Does (.inc (indexPos w)) S 1 (S.set (indexPos w) (S.reg (indexPos w)+1)):=Does.inc ..
  have dec_ : Does (.dec (countPos w)) T 1 (T.set (countPos w) (T.reg (countPos w)-1)):=Does.dec ..
  simp only [S,frame_index,frame_set_index] at inc_
  simp only [T,frame_count,Nat.add_sub_cancel,frame_set_count] at dec_
  exact Does.seq inc_ dec_

theorem loop_run (b : Fin k) (B : Printer Z (k+1)) (p : Fin k→Fin K) (w : Space K (3+B.scratch)) (s : Store Z K) (N : ℕ)
    (outside : Before p w) (clean : Clear s w) (bound : Limited s p N) :
    ∃t,t≤(loopFee B.fee).eval N ∧ Does (loopStmt b B p w) s t (write s (parts B (s.reg ∘ p) (s.reg (p b)))) :=by
  let v:=s.reg ∘ p
  let n:=s.reg (p b)
  let path:=fun r=>frame s w r (n-r) (parts B v (n-r))
  have cap : n≤N:=bound b
  have one (r : ℕ) (live : r<n) : ∃t,t≤B.fee.eval N+2 ∧ Does (more B p w) (path (r+1)) t (path r):=by
    let j:=n-(r+1)
    let os:=parts B v j
    let S:=frame s w (r+1) j os
    obtain ⟨h,hh,rec⟩:=B.run (names p w) (inner w) S N (nested w p outside)
      (frame_clear s w (r+1) j os clean) (frame_limit s w (r+1) j N os p outside bound (by dsimp [j];omega))
    change Does _ S h (write S (B.text ((frame s w (r+1) j os).reg ∘ names p w))) at rec
    rw [frame_names s w _ _ _ p outside,show write S (B.text (extend v j))=frame s w (r+1) j (os++B.text (extend v j)) from frame_write ..] at rec
    have step_:=Does.seq rec (shifted s w j r (os++B.text (extend v j)))
    have next : j+1=n-r:=by dsimp [j];omega
    have bytes : os++B.text (extend v j)=parts B v (n-r):=by rw [←next];simp [parts,os,List.range_succ]
    rw [bytes,next] at step_
    exact ⟨_,Nat.add_le_add_right hh 2,step_⟩
  obtain ⟨h,hh,rec⟩:=bounded_countdown (countPos w) (more B p w) path n (B.fee.eval N+2)
    (fun r _=>frame_count ..) one
  have start_ : path n=frame s w n 0 []:=by simp [path,parts]
  have last : path 0=frame s w 0 n (parts B v n):=by simp [path]
  rw [start_,last] at rec
  have end_:=cleared (frame s w 0 n (parts B v n)) (indexPos w)
  rw [frame_index,frame_set_index,frame_zero _ _ _ clean] at end_
  have actual:=Does.seq (start_count s w p b outside clean) (Does.seq rec end_)
  have iters:=Nat.mul_le_mul_left (1+(B.fee.eval N+2)) cap
  rw [show 1+(B.fee.eval N+2)=3+B.fee.eval N from by omega] at hh iters
  exact ⟨_,by change 7*n+2+(h+(2*n+1))≤(9*N+4)+(3+B.fee.eval N)*N;omega,actual⟩

def loop (b : Fin k) (B : Printer Z (k+1)) : Printer Z k where
  scratch:=3+B.scratch;fee:=loopFee B.fee;text:=fun v=>parts B v (v b)
  stmt:=loopStmt b B
  run:=loop_run b B

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.loop_run
