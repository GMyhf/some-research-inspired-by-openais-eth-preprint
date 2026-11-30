import Paper7.WordMultiTapeEmitterArithmetic

/-! Truncated subtraction uses two real countdown heads. A comparison
subsequently branches on the resulting zero test. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def reducePair (w : Space K (3+d)) : Stmt Z K:=.seq (.dec (countPos w)) (.dec (indexPos w))

theorem reduce_run (s : Store Z K) (w : Space K (3+d)) (x y : ℕ) :
    Does (.loop (countPos w) (reducePair w)) (frame s w y x []) (3*y+1) (frame s w 0 (x-y) []) :=by
  let path:=fun i=>frame s w i (x-(y-i)) []
  have next (i : ℕ) (hi : i<y) : Does (reducePair w) (path (i+1)) 2 (path i):=by
    let j:=x-(y-(i+1))
    let S:=frame s w (i+1) j []
    let T:=frame s w i j []
    have a : Does (.dec (countPos w)) S 1 (S.set (countPos w) (S.reg (countPos w)-1)):=Does.dec ..
    have b : Does (.dec (indexPos w)) T 1 (T.set (indexPos w) (T.reg (indexPos w)-1)):=Does.dec ..
    simp only [S,frame_count,Nat.add_sub_cancel,frame_set_count] at a
    simp only [T,frame_index,frame_set_index] at b
    have eq : j-1=x-(y-i):=by dsimp [j];omega
    rw [eq] at b
    exact Does.seq a b
  have real:=countdown (countPos w) (reducePair w) path y 2 (fun _ _=>frame_count ..) next
  simpa [path] using real

def minus (i j : Fin k) : Scalar k where
  value:=fun v=>v i-v j;size:=.input;fee:=.add (.mul (.fixed 17) .input) (.fixed 5)
  stmt:=fun p w=>.seq (copyAdd (p j) (countPos w) (tempPos w))
    (.seq (copyAdd (p i) (indexPos w) (tempPos w)) (.loop (countPos w) (reducePair w)))
  limit:=fun _ _ h=>(Nat.sub_le ..).trans (h i)
  run:=by
    intro Z K d p w s N outer clean h
    have a:=start_count s w p j outer clean
    have b:=add_index s w p i (s.reg (p j)) 0 outer clean
    rw [Nat.zero_add] at b
    have e:=reduce_run s w (s.reg (p i)) (s.reg (p j))
    refine ⟨_,?_,Does.seq a (Does.seq b e)⟩
    change 7*s.reg (p j)+2+(7*s.reg (p i)+2+(3*s.reg (p j)+1))≤17*N+5
    have:=h i;have:=h j;omega

def ifZero (i : Fin k) (a b : Printer Z k) : Printer Z k where
  scratch:=max a.scratch b.scratch
  fee:=.add (.fixed 1) (.add a.fee b.fee)
  text:=fun v=>if v i=0 then a.text v else b.text v
  stmt:=fun p w=>.cond (p i) (a.stmt p (w.trim (Nat.le_max_left ..))) (b.stmt p (w.trim (Nat.le_max_right ..)))
  run:=by
    intro K p w s N before clean h
    by_cases zero:s.reg (p i)=0
    · obtain ⟨u,hu,r⟩:=a.run p _ s N before (clean.trim (Nat.le_max_left ..)) h
      simp only [Function.comp_apply,if_pos zero]
      exact ⟨_,Nat.add_le_add_left (hu.trans (Nat.le_add_right ..)) 1,Does.yes zero r⟩
    · obtain ⟨u,hu,r⟩:=b.run p _ s N before (clean.trim (Nat.le_max_right ..)) h
      simp only [Function.comp_apply,if_neg zero]
      exact ⟨_,Nat.add_le_add_left (hu.trans (Nat.le_add_left ..)) 1,Does.no zero r⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.minus
