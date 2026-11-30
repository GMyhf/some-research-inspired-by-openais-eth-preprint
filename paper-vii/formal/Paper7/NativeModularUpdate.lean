import Paper7.NativeModularAffine

namespace Paper7.NativeModularAffine
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def update (w a b c modulus d:Term h):Family h:=
  .seq (program w a b c modulus d) (copyTemplate w (output w d) c)

theorem updated (w a b c modulus d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x y z n:ℕ)
    (positive:0<n) (fitValue:x*y+z<2^w.eval v) (fitModulus:n<2^w.eval v)
    (af:a.eval v+w.eval v≤d.eval v) (bf:b.eval v+w.eval v≤d.eval v)
    (cf:c.eval v+w.eval v≤d.eval v) (nf:modulus.eval v+w.eval v≤d.eval v)
    (ax:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x [])
    (by_:view m (b.eval v) (w.eval v)=BitStream.low (w.eval v) y [])
    (cz:view m (c.eval v) (w.eval v)=BitStream.low (w.eval v) z [])
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []):
    let out:=rows 0 m ((update w a b c modulus d).rows v)
    (∀ i : ℕ, i < d.eval v → (i < c.eval v ∨ c.eval v + w.eval v ≤ i) → out i = m i) ∧
      view out (c.eval v) (w.eval v)=BitStream.low (w.eval v) ((x*y+z)%n) []:=by
  let mid:=rows 0 m ((program w a b c modulus d).rows v)
  have run_:=computed w a b c modulus d v m x y z n positive fitValue fitModulus af bf cf nf ax by_ cz nn
  have later:=output_later w d v
  simp only [update,Family.rows,rows_append,copy_template]
  exact ⟨fun i hi away=>(copy_other _ _ _ _ mid away).trans (run_.1 i hi),
    (copy_value _ _ _ mid (Or.inr (cf.trans later))).trans run_.2⟩

end Paper7.NativeModularAffine
#print axioms Paper7.NativeModularAffine.updated
