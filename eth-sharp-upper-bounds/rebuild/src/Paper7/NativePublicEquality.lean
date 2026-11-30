import Paper7.NativeBinaryEqualityTemplate
import Paper7.NativePublicBinaryField

/-! Compare a real binary input field with a public numerical loop
index. The candidate's binary digits are physically generated and the
comparison flag is written to a real RAM cell; no digit advice is used. -/
namespace Paper7.NativePublicEquality
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  CircuitLanguages.Preparation

def width (s:Term k):Term k:=s.plus (.constant 1)
def field (s n b:Term k):Term k:=ResidueDigits.limit s n b
def flag (s n b:Term k):Term k:=(field s n b).plus (width s)
def code (s n a b:Term k):Family k:=
  .seq (NativePublicBinary.code s n b)
    (equalTemplate (width s) a (field s n b) (flag s n b))

theorem value (s n a b:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (fits:a.eval v+s.eval v+1≤b.eval v+1):
    let out:=rows 0 m ((code s n a b).rows v)
    out ((flag s n b).eval v)=
      decide (view m (a.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) (n.eval v) []).reverse) ∧
    ∀j:ℕ,j≤b.eval v → out j=m j:=by
  let next_:=rows 0 m ((NativePublicBinary.code s n b).rows v)
  have gen:=NativePublicBinary.generated s n b v m
  have space:=ResidueDigits.space s n b v
  have flagval:(flag s n b).eval v=(field s n b).eval v+(s.eval v+1):=rfl
  have wf:(width s).eval v=s.eval v+1:=rfl
  have left_:view next_ (a.eval v) (s.eval v+1)=view m (a.eval v) (s.eval v+1):=by
    apply view_congr
    intro i hi
    exact gen.2 _ (by omega)
  have ha:a.eval v+(width s).eval v≤(flag s n b).eval v:=by
    rw [wf,flagval]
    have end_:b.eval v<(field s n b).eval v:=space.2
    omega
  have hb:(field s n b).eval v+(width s).eval v≤(flag s n b).eval v:=by
    rw [wf,flagval]
  have eq_:=equal_value ((width s).eval v) (a.eval v) ((field s n b).eval v)
    ((flag s n b).eval v) next_ ha hb
  have literal:view next_ ((field s n b).eval v) (s.eval v+1)=
      (BitStream.low (s.eval v+1) (n.eval v) []).reverse:=gen.1
  rw [wf,left_,literal] at eq_
  dsimp only
  simp only [code,Family.rows,rows_append,equal_printed]
  refine ⟨eq_,?_⟩
  intro j hj
  apply (equal_old _ _ _ _ next_ ha hb j ?_).trans (gen.2 j hj)
  rw [flagval]
  have last_:b.eval v<(field s n b).eval v:=space.2
  omega

#print axioms value
end Paper7.NativePublicEquality
