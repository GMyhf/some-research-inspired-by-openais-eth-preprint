import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryView

/-! Assemble a contiguous finite source from three genuine protected
input slices. Every source byte is physically copied, in order. -/
namespace Paper7.NativeSourceTriple
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def code (u v w a b c dest:ℕ):List Row:=
  copyRows u a dest++copyRows v b (dest+u)++copyRows w c (dest+u+v)

theorem value (u v w a b c dest:ℕ) (m:ℤ→Bool)
    (ha:a+u≤dest) (hb:b+v≤dest) (hc:c+w≤dest):
    let out:=rows 0 m (code u v w a b c dest)
    (∀j:ℕ,j<dest → out j=m j) ∧
    view out dest (u+v+w)=view m a u++view m b v++view m c w:=by
  let m1:=rows 0 m (copyRows u a dest)
  let m2:=rows 0 m1 (copyRows v b (dest+u))
  let m3:=rows 0 m2 (copyRows w c (dest+u+v))
  have old1 (j:ℕ) (hj:j<dest):m1 j=m j:=copy_other u a dest j m (Or.inl hj)
  have old2 (j:ℕ) (hj:j<dest):m2 j=m j:=
    (copy_other v b (dest+u) j m1 (Or.inl (by omega))).trans (old1 j hj)
  have old3 (j:ℕ) (hj:j<dest):m3 j=m j:=
    (copy_other w c (dest+u+v) j m2 (Or.inl (by omega))).trans (old2 j hj)
  have bdata:view m1 b v=view m b v:=by
    apply view_congr;intro i hi;exact old1 _ (by omega)
  have cdata:view m2 c w=view m c w:=by
    apply view_congr;intro i hi;exact old2 _ (by omega)
  have first:view m3 dest u=view m a u:=by
    apply Eq.trans ?_ (copy_value u a dest m (Or.inl ha))
    apply view_congr
    intro i hi
    exact (copy_other w c (dest+u+v) (dest+i) m2 (Or.inl (by omega))).trans
      (copy_other v b (dest+u) (dest+i) m1 (Or.inl (by omega)))
  have second:view m3 (dest+u) v=view m b v:=by
    apply Eq.trans ?_ ((copy_value v b (dest+u) m1 (Or.inl (by omega))).trans bdata)
    apply view_congr
    intro i hi
    exact copy_other w c (dest+u+v) (dest+u+i) m2 (Or.inl (by omega))
  have third:view m3 (dest+u+v) w=view m c w:=
    (copy_value w c (dest+u+v) m2 (Or.inl (by omega))).trans cdata
  dsimp only
  simp only [code,rows_append]
  refine ⟨old3,?_⟩
  change view m3 dest (u+v+w)=_
  rw [view_append,view_append,first,second,←Nat.add_assoc,third]

def codeT (u v w a b c dest:Term k):Family k:=
  .seq (.seq (copyTemplate u a dest) (copyTemplate v b (dest.plus u)))
    (copyTemplate w c ((dest.plus u).plus v))

theorem printed (u v w a b c dest:Term k) (params:Fin k→ℕ):
    (codeT u v w a b c dest).rows params=
      code (u.eval params) (v.eval params) (w.eval params) (a.eval params)
        (b.eval params) (c.eval params) (dest.eval params):=by
  simp only [codeT,Family.rows,copy_template,Term.plus,Term.eval,Bin.eval,code]

#print axioms value
#print axioms printed
end Paper7.NativeSourceTriple
