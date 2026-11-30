import Paper7.NativeSourceWindow
import Paper7.NativeFamilyMemory
import Paper7.WordMultiTapeFamilyWindow

/-! Invoke any fixed finite-source row program inside a larger actual
computation. The caller computes and clears the entire addressed window,
copies the source and runs the relocated program while retaining all
earlier live registers and metadata. -/
namespace Paper7.NativeFamilySubcall
open NativeBinary NativeFamilyBounds WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def parameters (args:Fin k→Term d):Term d:=Family.Window.term args (NativeFamilyGuard.parameters k)
def span (F:Family k) (args:Fin k→Term d) (n live:Term d):Term d:=
  ((feeTerm (parameters args) (familyFee F)).plus n).plus (live.plus (.constant 1))
def code (F:Family k) (args:Fin k→Term d) (n a base live:Term d):Family d:=
  .seq (.seq (zeroTemplate (span F args n live) base) (copyTemplate n a base))
    (Family.Window.place F args base)

theorem inside (F:Family k) (args:Fin k→Term d) (n live:Term d) (v:Fin d→ℕ):
    Inside ((span F args n live).eval v) (F.rows (Family.Window.args args v)):=by
  have bound:=family_bound F (Family.Window.args args v)
    ((NativeFamilyGuard.parameters k).eval (Family.Window.args args v))
    (NativeFamilyGuard.parameters_bound _)
  apply NativeFamilyMemory.weaken bound
  simp only [span,Term.plus,Term.eval,Bin.eval,fee_term,parameters,Family.Window.term_value]
  omega

theorem live_bound (F:Family k) (args:Fin k→Term d) (n live:Term d) (v:Fin d→ℕ):
    live.eval v<(span F args n live).eval v:=by
  simp only [span,Term.plus,Term.eval,Bin.eval]
  omega

theorem value (F:Family k) (args:Fin k→Term d) (n a base live:Term d) (v:Fin d→ℕ)
    (m:ℤ→Bool) (xs:List Bool) (len:n.eval v=xs.length)
    (fits:a.eval v+n.eval v≤base.eval v) (input:view m (a.eval v) (n.eval v)=xs):
    let out:=rows 0 m ((code F args n a base live).rows v)
    (∀j:ℕ,j<base.eval v → out j=m j) ∧
    ∀j:ℕ,j<(span F args n live).eval v → out (base.eval v+j:ℕ)=
      rows 0 (NativeBinary.memory xs) (F.rows (Family.Window.args args v)) j:=by
  let S:ℕ:=(span F args n live).eval v
  let B:ℕ:=base.eval v
  let init:=rows 0 m (NativeSourceWindow.prepareRows S (n.eval v) (a.eval v) B)
  let logical:=Flat.logical (B+·) init
  have initialized:=NativeSourceWindow.initialized S (a.eval v) B m xs
    (by rw [←len];exact fits) (by rw [←len];exact input)
  have same:∀j:ℕ,j<S → logical j=NativeBinary.memory xs j:=by
    intro j hj
    have h:=initialized j hj
    rw [←len] at h
    simpa only [logical,Flat.logical,Int.toNat_natCast] using h
  have run_:=Family.Window.run_exact F args base v init logical (by
    intro j
    simp only [logical,Flat.logical,Int.toNat_natCast,B])
  have correct:=NativeFamilyMemory.congr_below S (F.rows (Family.Window.args args v)) logical
    (NativeBinary.memory xs) (inside F args n live v) same
  dsimp only
  simp only [code,Family.rows,rows_append,zero_template,copy_template]
  refine ⟨?_,?_⟩
  · intro j hj
    simpa only [init,NativeSourceWindow.prepareRows,rows_append,S,B] using
      (run_.2 j hj).trans (NativeSourceWindow.old S (n.eval v) (a.eval v) B m j hj)
  · intro j hj
    simpa only [init,NativeSourceWindow.prepareRows,rows_append,S,B] using (run_.1 j).trans (correct j hj)

#print axioms value
end Paper7.NativeFamilySubcall
