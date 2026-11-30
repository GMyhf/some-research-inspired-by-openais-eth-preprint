import Paper7.WordMultiTapeEmitterLayout

/-! A computed coordinate is formed on a real initially blank head.
A nested printer may use it as an ordinary bound or emitted field.
Substitution in a positive polynomial exposes the whole clock. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def Fee.subst (g : Fee) : Fee→Fee
  | .fixed c=>.fixed c | .input=>g | .add a b=>.add (subst g a) (subst g b) | .mul a b=>.mul (subst g a) (subst g b)

theorem Fee.eval_subst (f g : Fee) (N : ℕ) : (g.subst f).eval N=f.eval (g.eval N):=by
  induction f <;> simp_all [Fee.subst,Fee.eval]

structure Scalar (k : ℕ) where
  value : (Fin k→ℕ)→ℕ
  size : Fee
  fee : Fee
  stmt {Z : Type} {K d : ℕ} (p : Fin k→Fin K) (w : Space K (3+d)) : Stmt Z K
  limit (v : Fin k→ℕ) (N : ℕ) (h : ∀i,v i≤N) : value v≤size.eval N
  run {Z : Type} {K d : ℕ} (p : Fin k→Fin K) (w : Space K (3+d)) (s : Store Z K) (N : ℕ)
    (outside : Before p w) (clean : Clear s w) (h : Limited s p N) :
      ∃t,t≤fee.eval N ∧ Does (stmt p w) s t (frame s w 0 (value (s.reg ∘ p)) [])

def bindStmt (E : Scalar k) (A : Printer Z (k+1)) (p : Fin k→Fin K) (w : Space K (3+A.scratch)) : Stmt Z K:=
  .seq (E.stmt p w) (.seq (A.stmt (names p w) (inner w)) (clear (indexPos w)))

def bindFee (E : Scalar k) (f : Fee) : Fee:=
  .add E.fee (.add ((Fee.add .input E.size).subst f) (.add (.mul (.fixed 2) E.size) (.fixed 1)))

theorem bind_run (E : Scalar k) (A : Printer Z (k+1)) (p : Fin k→Fin K) (w : Space K (3+A.scratch))
    (s : Store Z K) (N : ℕ) (outer : Before p w) (clean : Clear s w) (h : Limited s p N) :
    ∃t,t≤(bindFee E A.fee).eval N ∧ Does (bindStmt E A p w) s t
      (write s (A.text (extend (s.reg ∘ p) (E.value (s.reg ∘ p))))) :=by
  let j:=E.value (s.reg ∘ p)
  let T:=N+E.size.eval N
  let S:=frame s w 0 j []
  obtain ⟨u,hu,start_⟩:=E.run p w s N outer clean h
  have small : j≤E.size.eval N:=E.limit _ _ h
  have old : Limited s p T:=fun i=>(h i).trans (Nat.le_add_right ..)
  obtain ⟨v,hv,inside⟩:=A.run (names p w) (inner w) S T (nested w p outer) (frame_clear s w 0 j [] clean)
    (frame_limit s w 0 j T [] p outer old (by dsimp [T];omega))
  change Does _ (frame s w 0 j []) v (write (frame s w 0 j []) (A.text ((frame s w 0 j []).reg ∘ names p w))) at inside
  rw [frame_names _ _ _ _ _ _ outer,frame_write,List.nil_append] at inside
  let out:=A.text (extend (s.reg ∘ p) j)
  have finish:=cleared (frame s w 0 j out) (indexPos w)
  rw [frame_index,frame_set_index,frame_zero _ _ _ clean] at finish
  refine ⟨_,?_,Does.seq start_ (Does.seq inside finish)⟩
  change u+(v+(2*j+1))≤E.fee.eval N+(((Fee.add .input E.size).subst A.fee).eval N+(2*E.size.eval N+1))
  rw [Fee.eval_subst]
  change v≤A.fee.eval ((Fee.add .input E.size).eval N) at hv
  omega

def bind (E : Scalar k) (A : Printer Z (k+1)) : Printer Z k where
  scratch:=3+A.scratch;fee:=bindFee E A.fee;text:=fun v=>A.text (extend v (E.value v))
  stmt:=bindStmt E A
  run:=bind_run E A

theorem blank_frame (s : Store Z K) (w : Space K (3+d)) (clean : Clear s w) : frame s w 0 0 []=s:=by
  simpa [write] using frame_zero s w [] clean

theorem frame_temp (s : Store Z K) (w : Space K (3+d)) (j u : ℕ) (xs : List Z) (clean : Clear s w) :
    (frame s w j u xs).reg (tempPos w)=0:=by
  simp only [frame,if_neg (Ne.symm (separate w).2.1),if_neg (Ne.symm (separate w).2.2)]
  exact clean ⟨2,by omega⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.bind_run
