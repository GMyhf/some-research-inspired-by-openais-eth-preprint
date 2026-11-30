import Paper7.NativeHermiteNodalRecipe

namespace Paper7.NativeHermiteMachine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem flag_inside (Q H q j:ℕ) (hq:q<Q) (hj:j<H):2+Q+q*H+j<space Q H:=by
  have h:=Nat.mul_le_mul_right H hq;rw [Nat.succ_mul] at h
  unfold space;omega

theorem nodal_safe (q h i:Term k) (y:Recipe k) (v:Fin k→ℕ) (s:ℕ→ℤ) (B:ℕ)
    (space_:space (q.eval v) (h.eval v)≤B) (input_:y.Legal v B):
    (nodal q h i y).Legal v B:=by
  let Q:=q.eval v;let H:=h.eval v
  have fix_:1<B:=by change 2+Q+Q*H≤B at space_;omega
  intro j hj;let t:=extend v j
  change (if idx.eval t=i.up.eval t then oneR.Legal t B else _) 
  split
  · exact fix_
  · intro b hb;let u:=extend t b
    have slot_:idx.eval t=j:=idx_value .. 
    have size:h.up.eval t=H:=Term.lifted .. 
    have cell:(flag q.up.up h.up.up idx.up idx).eval u=2+Q+j*H+b:=by
      simp only [u,t,flag,site,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,idx_value,Q,H]
    have inside:(Recipe.read (flag q.up.up h.up.up idx.up idx)).Legal u B:=by
      change (flag q.up.up h.up.up idx.up idx).eval u<B
      rw [cell];exact (flag_inside Q H j b hj (size ▸ hb)).trans_le space_
    let diff:=minusR y.lift (.read (site idx))
    have saved:diff.Legal t B:=by
      refine ⟨(y.lifted v j s B).2.mpr input_,?_⟩
      change 2+idx.eval t<B;rw [slot_];change 2+Q+Q*H≤B at space_;change j<Q at hj;omega
    exact ⟨fix_,inside,(diff.lifted t b s B).2.mpr saved,fix_⟩

end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.nodal_safe
