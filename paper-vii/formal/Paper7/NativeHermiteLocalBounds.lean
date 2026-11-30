import Paper7.NativeHermiteNodalBound
import Paper7.NativeHermitePackedRecipe

namespace Paper7.NativeHermiteMachine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem local_safe (q h i m j b:Term k) (v:Fin k→ℕ) (s:ℕ→ℤ) (inside:i.eval v<q.eval v):
    let B:=space (q.eval v) (h.eval v)
    (localPacked q h i m j b).Legal v B ∧ (denom q h i m).Legal v B ∧ (outer q h i).Legal v B:=by
  let B:=space (q.eval v) (h.eval v)
  have pos:1<B:=by dsimp only [B,space];omega
  have n:(atNode i).Legal v B:=by change 2+i.eval v<2+q.eval v+q.eval v*h.eval v;omega
  have e:(radix b).Legal v B:=((plusR oneR oneR).powered (addi b 1) v s B).2 ⟨pos,pos⟩
  have den_:(D q h i).Legal v B:=nodal_safe q h i _ v s B le_rfl n
  have err:(error q h i b).Legal v B:=⟨den_,nodal_safe q h i _ v s B le_rfl ⟨n,e⟩⟩
  refine ⟨⟨((radix b).powered j v s B).2 e,?_⟩,((D q h i).powered (addi m 1) v s B).2 den_,
    nodal_safe q h i _ v s B le_rfl (by change 0<B;omega)⟩
  intro r _
  exact ⟨((D q h i).lift.powered (m.up.minus idx) (extend v r) s B).2 (((D q h i).lifted v r s B).2.mpr den_),
    ((error q h i b).lift.powered idx (extend v r) s B).2 (((error q h i b).lifted v r s B).2.mpr err)⟩
end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.local_safe
