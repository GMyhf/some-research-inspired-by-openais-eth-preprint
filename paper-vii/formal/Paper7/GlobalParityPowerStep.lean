import Paper7.GlobalParityPowerSelect

/-! The original exponent bit controls a real square, multiplication
by the fixed field base, and whole-word mux. One chronological step
stores its result after its two intermediate words. -/
noncomputable section
namespace Paper7.GlobalParityFieldArithmetic
open GlobalParityBinaryTower NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def plusWord (a M:Term k):Term k:=a.plus M
def advance (B M A flag q:Term k):Family k:=
  let s:=plusWord q M;let p:=plusWord s M;let d:=plusWord p M
  .seq (multiply B M q q s) (.seq (multiply B M A s p) (selectWord M flag p s d))
theorem advanced (i:ℕ) (B M A flag q:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (size:M.eval v=width i)
    (z x:(tower i).K) (b:Bool) (baseBound:A.eval v+width i≤q.eval v) (flagBound:flag.eval v<q.eval v)
    (hx:Holds i (q.eval v) m x) (hz:Holds i (A.eval v) m z) (eb:m (flag.eval v)=b) (T:Table i (B.eval v) (q.eval v) m):
    let out:=rows 0 m ((advance B M A flag q).rows v)
    agree (q.eval v+width i) out m ∧ Holds i (q.eval v+3*width i) out (if b then z*(x*x) else x*x):=by
  let s:=plusWord q M;let p:=plusWord s M;let d:=plusWord p M
  have s_ :s.eval v=q.eval v+width i:=by change q.eval v+M.eval v=_;rw [size]
  have p_ :p.eval v=s.eval v+width i:=by change s.eval v+M.eval v=_;rw [size]
  have d_ :d.eval v=p.eval v+width i:=by change p.eval v+M.eval v=_;rw [size]
  let m1:=rows 0 m ((multiply B M q q s).rows v)
  let m2:=rows 0 m1 ((multiply B M A s p).rows v)
  have T0:=table_kept i (B.eval v) (q.eval v) (s.eval v) m m (fun _ _=>rfl) (by omega) T
  obtain ⟨o1,h1⟩:=from_buffers i B M q q s v m size x x hx hx (by omega) (by omega) T0
  have T1:=table_kept i (B.eval v) (s.eval v) (p.eval v) m m1 o1 (by omega) T0
  have z1:=moved i (A.eval v) (s.eval v) m m1 o1 (by omega) z hz
  obtain ⟨o2,h2⟩:=from_buffers i B M A s p v m1 size z (x*x) z1 h1 (by omega) (by omega) T1
  have sq:=moved i (s.eval v) (p.eval v) m1 m2 o2 (by omega) (x*x) h1
  have f:m2 (flag.eval v)=b:=(o2 _ (by omega)).trans ((o1 _ (by omega)).trans eb)
  obtain ⟨o3,h3⟩:=selected i M flag p s d v m2 size (z*(x*x)) (x*x) b (by omega) f h2 sq (by omega) (by omega)
  have offset:d.eval v=q.eval v+3*width i:=by omega
  simp only [advance,Family.rows,rows_append]
  exact ⟨fun j hj=>(o3 j (by omega)).trans ((o2 j (by omega)).trans (o1 j (by omega))),offset ▸ h3⟩
#print axioms advanced
end Paper7.GlobalParityFieldArithmetic
end
