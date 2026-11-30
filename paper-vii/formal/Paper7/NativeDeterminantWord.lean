import Paper7.NativeAffineWord
import Paper7.NativeBinarySubtractTemplate

namespace Paper7.NativeDeterminantWord
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def p1 (w d:Term h):Term h:=accTerm d w w
def c1 (w d:Term h):Term h:=(p1 w d).plus w
def d2 (w d:Term h):Term h:=(c1 w d).plus (.constant 4)
def p2 (w d:Term h):Term h:=accTerm (d2 w d) w w
def c2 (w d:Term h):Term h:=(p2 w d).plus w
def diff (w d:Term h):Term h:=(c2 w d).plus (.constant 4)
def output (w d:Term h):Term h:=(diff w d).plus w
def program (w a b c e d:Term h):Family h:=
  .seq (mulTemplate w w a b d (c1 w d))
    (.seq (mulTemplate w w c e (d2 w d) (c2 w d))
      (subTemplate w (p1 w d) (p2 w d) (diff w d) ((diff w d).plus ((.constant 2:Term h).times w))))

theorem computed (w a b c e d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (A B C E:Word (w.eval v))
    (af:a.eval v+w.eval v≤d.eval v) (bf:b.eval v+w.eval v≤d.eval v)
    (cf:c.eval v+w.eval v≤d.eval v) (ef:e.eval v+w.eval v≤d.eval v)
    (ab:view m (a.eval v) (w.eval v)=encode (w.eval v) A)
    (bb:view m (b.eval v) (w.eval v)=encode (w.eval v) B)
    (cb:view m (c.eval v) (w.eval v)=encode (w.eval v) C)
    (eb:view m (e.eval v) (w.eval v)=encode (w.eval v) E):
    let out:=rows 0 m ((program w a b c e d).rows v)
    view out ((output w d).eval v) (w.eval v)=encode (w.eval v) (A*B-C*E) ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  have p1v:(p1 w d).eval v=acc (d.eval v) (w.eval v) (w.eval v):=acc_term ..
  have c1v:(c1 w d).eval v=(p1 w d).eval v+w.eval v:=rfl
  have d2v:(d2 w d).eval v=(c1 w d).eval v+4:=rfl
  have p2v:(p2 w d).eval v=acc ((d2 w d).eval v) (w.eval v) (w.eval v):=acc_term ..
  have c2v:(c2 w d).eval v=(p2 w d).eval v+w.eval v:=rfl
  have dv:(diff w d).eval v=(c2 w d).eval v+4:=rfl
  have ov:(output w d).eval v=(diff w d).eval v+w.eval v:=rfl
  have low1:d.eval v≤(p1 w d).eval v:=by rw [p1v];unfold acc;omega
  have low2:(d2 w d).eval v≤(p2 w d).eval v:=by rw [p2v];unfold acc;omega
  let one:=rows 0 m (mulRows (w.eval v) (w.eval v) (a.eval v) (b.eval v) (d.eval v) ((c1 w d).eval v))
  let two:=rows 0 one (mulRows (w.eval v) (w.eval v) (c.eval v) (e.eval v) ((d2 w d).eval v) ((c2 w d).eval v))
  have first:view one ((p1 w d).eval v) (w.eval v)=encode (w.eval v) (A*B):=by
    rw [p1v]
    exact word_mul _ _ _ _ _ m A B af bf (by rw [←p1v,c1v]) ab bb
  have old1:∀j:ℕ,j<d.eval v → one j=m j:=fun j hj=>mul_old _ _ _ _ _ _ _ af bf (by rw [←p1v,c1v]) j hj
  have fields (pos:ℕ) (fit:pos+w.eval v≤d.eval v):view one pos (w.eval v)=view m pos (w.eval v):=
    below_view m one (d.eval v) pos (w.eval v) old1 fit
  have second:view two ((p2 w d).eval v) (w.eval v)=encode (w.eval v) (C*E):=by
    rw [p2v]
    exact word_mul _ _ _ _ _ one C E (by omega) (by omega) (by rw [←p2v,c2v])
      ((fields _ cf).trans cb) ((fields _ ef).trans eb)
  have old2:∀j:ℕ,j<(d2 w d).eval v → two j=one j:=fun j hj=>
    mul_old _ _ _ _ _ _ _ (by omega) (by omega) (by rw [←p2v,c2v]) j hj
  have kept:view two ((p1 w d).eval v) (w.eval v)=encode (w.eval v) (A*B):=
    (below_view one two ((d2 w d).eval v) _ _ old2 (by omega)).trans first
  have result:=word_sub (w.eval v) ((p1 w d).eval v) ((p2 w d).eval v) ((diff w d).eval v)
    ((diff w d).eval v+2*w.eval v) two (A*B) (C*E) (by omega) (by omega) le_rfl kept second
  simp only [program,Family.rows,rows_append,mul_template,sub_template,Term.plus,Term.eval,Bin.eval,Term.times_value,ov]
  refine ⟨result,?_⟩
  intro j hj
  exact (sub_old _ _ _ _ _ two (by omega) le_rfl j (by omega)).trans
    ((old2 j (by omega)).trans (old1 j hj))

end Paper7.NativeDeterminantWord
#print axioms Paper7.NativeDeterminantWord.computed
