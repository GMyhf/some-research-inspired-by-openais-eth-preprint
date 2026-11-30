import Paper7.QuadraticVerifierPhysicalWalshEntries

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

theorem least (a : Affine n) (i : Fin n):QuadraticVerifier.pivot a=some i ↔
    a.l i=1 ∧ ∀j : Fin n,j < i→a.l j=0:=by
  let R:=poly a.c a.l (fun _ _=>0)
  have l:(affinePart R).l=a.l:=by funext j;simp [R,affinePart]
  simpa only [QuadraticVerifier.pivot,l] using least_linear R i

theorem old_dim (M : Term k) (v : Fin k→ℕ) (dim:M.eval v=n):(successor M).eval v=n+1:=by
  change M.eval v+1=n+1;rw [dim]

def picked (M at_ i : Term k):Formula k:=
  let N:=successor M;let j:=last k
  let earlier_:=Formula.any M (whenLT j i.up (lL N.up at_.up j) (.fixed false))
  binary (fun a b=>a && !b) (lL N at_ i) earlier_

theorem picked_value (M at_ i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1)) (I : Fin n)
    (src:Stored m bound (at_.eval v) q) (dim:M.eval v=n) (iv:i.eval v=I.val):
    (picked M at_ i).Yields v m bound (decide (QuadraticVerifier.pivot (q.slope 0)=some I)):=by
  let a:=q.slope 0;let N:=successor M;have nd:N.eval v=n+1:=old_dim M v dim
  let f:=fun j : Fin n=>if j < I then Tape.bit (a.l j) else false
  have early:=bounded M _ v m bound n f dim (fun j=>by
    let V:=CounterCode.Stmt.Emitter.extend v j.val
    have item:=left_lin N.up at_.up (last k) V m bound q j (by simpa only [V,Term.lifted] using src)
      (by simpa only [V,Term.lifted] using nd) (last_value ..)
    simpa only [V,Term.lifted,last_value,iv,f,a] using lift_lt (last k) i.up _ _ item (fixed_yields false V m bound))
  have body:=binary_results (fun x y=>x && !y) _ _ (left_lin N at_ i v m bound q I src nd iv) early
  refine ⟨body.1,body.2.trans ?_⟩;apply Bool.eq_iff_iff.mpr
  simp [f,least,Tape.bit,not_and,a]
  intro _;constructor
  · intro each j hj;exact (field_zero_or_one _).resolve_right (each j hj)
  · intro each j hj;rw [each j hj];decide

def existsPair (M at_ : Term k):Formula k:=Formula.any M (picked M.up at_.up (last k))

theorem exists_value (M at_ : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1))
    (src:Stored m bound (at_.eval v) q) (dim:M.eval v=n):
    (existsPair M at_).Yields v m bound (QuadraticVerifier.pivot (q.slope 0)).isSome:=by
  have r:=bounded M _ v m bound n (fun i=>decide (QuadraticVerifier.pivot (q.slope 0)=some i)) dim (fun i=>by
    let V:=CounterCode.Stmt.Emitter.extend v i.val
    exact picked_value M.up at_.up (last k) V m bound q i (by simpa only [V,Term.lifted] using src)
      (by simpa only [V,Term.lifted] using dim) (last_value ..))
  refine ⟨r.1,r.2.trans ?_⟩;cases QuadraticVerifier.pivot (q.slope 0) <;>simp

def twice (M at_ : Term k):Formula k:=binary (fun p c=>!p && !c) (existsPair M at_) (lC (successor M) at_)
def killed (M at_ : Term k):Formula k:=binary (fun p c=>!p && c) (existsPair M at_) (lC (successor M) at_)

theorem gains (M at_ : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1))
    (src:Stored m bound (at_.eval v) q) (dim:M.eval v=n):
    (twice M at_).Yields v m bound (decide (gain q=.twice)) ∧ (killed M at_).Yields v m bound (decide (gain q=.zero)):=by
  have x:=exists_value M at_ v m bound q src dim;have c:=left_const (successor M) at_ v m bound q src (old_dim M v dim)
  have t:=binary_results (fun p c=>!p && !c) _ _ x c;have z:=binary_results (fun p c=>!p && c) _ _ x c
  cases ch:QuadraticVerifier.pivot (q.slope 0) <;>rcases field_zero_or_one (q.slope 0).c with digit|digit <;>
    simpa [twice,killed,gain,ch,Tape.bit,digit] using And.intro t z

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.gains

