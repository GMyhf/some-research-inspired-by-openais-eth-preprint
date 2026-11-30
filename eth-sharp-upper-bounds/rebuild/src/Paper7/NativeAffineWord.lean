import Paper7.NativeBinaryMultiplyTemplate
import Paper7.NativeBinaryWords

namespace Paper7.NativeAffineWord
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def productAt (w d:Term h):Term h:=accTerm d w w
def carry (w d:Term h):Term h:=(productAt w d).plus w
def resultAt (w d:Term h):Term h:=(carry w d).plus (.constant 4)
def program (w a b c d:Term h):Family h:=
  .seq (mulTemplate w w a b d (carry w d))
    (addTemplate w (productAt w d) c (resultAt w d) ((resultAt w d).plus w) false)

theorem computed (w a b c d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x y z:Word (w.eval v))
    (af:a.eval v+w.eval v≤d.eval v) (bf:b.eval v+w.eval v≤d.eval v) (cf:c.eval v+w.eval v≤d.eval v)
    (ax:view m (a.eval v) (w.eval v)=encode (w.eval v) x)
    (by_:view m (b.eval v) (w.eval v)=encode (w.eval v) y)
    (cz:view m (c.eval v) (w.eval v)=encode (w.eval v) z):
    let out:=rows 0 m ((program w a b c d).rows v)
    view out ((resultAt w d).eval v) (w.eval v)=encode (w.eval v) (x*y+z) ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  let mid:=rows 0 m (mulRows (w.eval v) (w.eval v) (a.eval v) (b.eval v) (d.eval v) ((carry w d).eval v))
  have pv:(productAt w d).eval v=acc (d.eval v) (w.eval v) (w.eval v):=acc_term ..
  have cv:(carry w d).eval v=(productAt w d).eval v+w.eval v:=rfl
  have rv:(resultAt w d).eval v=(carry w d).eval v+4:=rfl
  have lower:d.eval v≤(productAt w d).eval v:=by rw [pv];unfold acc;omega
  have prod:=word_mul (w.eval v) (a.eval v) (b.eval v) (d.eval v) ((carry w d).eval v) m x y
    af bf (by rw [cv,pv]) ax by_
  have old:∀j:ℕ,j<d.eval v → mid j=m j:=fun j hj=>mul_old _ _ _ _ _ _ _ af bf (by rw [cv,pv]) j hj
  have zmid:view mid (c.eval v) (w.eval v)=encode (w.eval v) z:=
    (below_view m mid (d.eval v) _ _ old cf).trans cz
  have plus:=word_add (w.eval v) ((productAt w d).eval v) (c.eval v) ((resultAt w d).eval v)
    ((resultAt w d).eval v+w.eval v) mid (x*y) z (by omega) (by omega) le_rfl
    (by rw [pv];exact prod) zmid
  simp only [program,Family.rows,rows_append,mul_template,add_template,Term.plus,Term.eval,Bin.eval]
  refine ⟨plus,?_⟩
  intro j hj
  exact (add_old _ _ _ _ _ mid false (by omega) (by omega) le_rfl j (by omega)).trans (old j hj)

end Paper7.NativeAffineWord
#print axioms Paper7.NativeAffineWord.computed
