import Paper7.AlgebraPermissionGaussianWordDivide
import Paper7.NativeBinaryMultiplyTemplate

/-! The two products and subtraction of a single fraction-free
elimination cell, with arbitrary live register addresses in the same
table bank and an explicit fresh destination for each complete word. -/
namespace Paper7.PermissionGaussianNumerator
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def pOut (w d:ℕ):=acc d w w
def carry (w d:ℕ):=pOut w d+w
def next (w d:ℕ):=carry w d+4
def pT (w d:Term n):=accTerm d w w
def cT (w d:Term n):=(pT w d).plus w
def nT (w d:Term n):=(cT w d).plus (.constant 4)
def subAt (w d:ℕ):=next w (next w d)
def out (w d:ℕ):=subAt w d+w
def end_ (w d:ℕ):=subAt w d+2*w+4
def subT (w d:Term n):=nT w (nT w d)
def outT (w d:Term n):=(subT w d).plus w
def endT (w d:Term n):=((subT w d).plus ((Term.constant 2).times w)).plus (.constant 4)

def code_ (w a b c e d:ℕ):List Row:=
  mulRows w w a b d (carry w d)++mulRows w w c e (next w d) (carry w (next w d))++
    subRows w (pOut w d) (pOut w (next w d)) (subAt w d) (subAt w d+2*w)
def emit (w a b c e d:Term n):Family n:=.seq (mulTemplate w w a b d (cT w d))
  (.seq (mulTemplate w w c e (nT w d) (cT w (nT w d)))
    (subTemplate w (pT w d) (pT w (nT w d)) (subT w d) ((subT w d).plus ((Term.constant 2).times w))))

theorem printed (w a b c e d:Term n) (v:Fin n→ℕ):(emit w a b c e d).rows v=
    code_ (w.eval v) (a.eval v) (b.eval v) (c.eval v) (e.eval v) (d.eval v):=by
  simp only [emit,Family.rows,mul_template,sub_template,code_,pT,cT,nT,subT,acc_term,pOut,carry,next,
    subAt,Term.plus,Term.times_value,Term.eval,Bin.eval,List.append_assoc]

theorem ranges (w d:ℕ):d≤next w d ∧ pOut w d+w≤next w d ∧
    d≤subAt w d ∧ out w d+w≤end_ w d:=by
  have h:d≤acc d w w:=by unfold acc;omega
  unfold next carry subAt out end_ pOut;unfold next carry subAt pOut;unfold next carry pOut;unfold acc;omega

theorem value (w a b c e d:ℕ) (m:ℤ→Bool) (x y z h:Word w)
    (ha:a+w≤d) (hb:b+w≤d) (hc:c+w≤d) (he:e+w≤d)
    (av:view m a w=encode w x) (bv:view m b w=encode w y) (cv:view m c w=encode w z) (ev:view m e w=encode w h):
    let R:=rows 0 m (code_ w a b c e d)
    (∀i:ℕ,i<d → R i=m i) ∧ view R (out w d) w=encode w (x*y-z*h):=by
  let d₂:=next w d
  let d₃:=subAt w d
  let s:=rows 0 m (mulRows w w a b d (carry w d))
  let t:=rows 0 s (mulRows w w c e d₂ (carry w d₂))
  have d₁:d≤d₂:=(ranges ..).1
  have d₂ge:d₂≤d₃:=(ranges w d₂).1
  have first (i:ℕ) (lo:i<d):s i=m i:=mul_old w w a b d _ m ha hb le_rfl i lo
  have second (i:ℕ) (lo:i<d₂):t i=s i:=mul_old w w c e d₂ _ s (hc.trans d₁) (he.trans d₁) le_rfl i lo
  have lhs:view t (pOut w d) w=encode w (x*y):=
    (below_view s t d₂ (pOut w d) w second (ranges w d).2.1).trans
      (word_mul w a b d (carry w d) m x y ha hb le_rfl av bv)
  have rhs:view t (pOut w d₂) w=encode w (z*h):=word_mul w c e d₂ (carry w d₂) s z h
    (hc.trans d₁) (he.trans d₁) le_rfl ((below_view m s d c w first hc).trans cv) ((below_view m s d e w first he).trans ev)
  have lfit:pOut w d+w≤d₃:=(ranges w d).2.1.trans d₂ge
  have rfit:pOut w d₂+w≤d₃:=(ranges w d₂).2.1
  simp only [code_,rows_append]
  refine ⟨fun i lo=>(sub_old w _ _ d₃ (d₃+2*w) t lfit le_rfl i (by omega)).trans ((second i (by omega)).trans (first i lo)),?_⟩
  exact word_sub w (pOut w d) (pOut w d₂) d₃ (d₃+2*w) t _ _ lfit rfit le_rfl lhs rhs

#print axioms printed
#print axioms value
end Paper7.PermissionGaussianNumerator
