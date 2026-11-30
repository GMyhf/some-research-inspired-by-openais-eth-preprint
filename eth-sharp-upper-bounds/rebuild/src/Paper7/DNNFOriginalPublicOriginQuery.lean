import Paper7.DNNFOriginalPublicOriginCircuit

/-! The finite search is compiled with two bounded Boolean accumulators.
Every successful bit refers to the same compressed postorder row. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Formula
open OrdinarySource

def query (src b N w i j : Term d) (pin : Pin) : Formula d:=
  .any (inc N) (.any (inc N.up)
    (atom src.up.up b.up.up N.up.up w.up.up i.up.up j.up.up ((Term.var (Fin.last d)).up) (.var (Fin.last (d+1))) pin))

theorem query_result (src b N w i j : Term d) (pin : Pin) (v : Fin d→ℕ) (m : ℤ→Bool) (s : Shape V) (dst : ℕ)
    (file : Input (postorder s) m (src.eval v) (b.eval v) dst) (len : N.eval v=(postorder s).length) :
    (query src b N w i j pin).Yields v m dst (read pin (j.eval v) ((generate (w.eval v) (postorder s))[i.eval v]?)):=by
  rw [←searched];unfold query search
  have count : (inc N).eval v=(postorder s).length+1:=by change N.eval v+1=_;rw [len]
  rw [←count]
  apply any_results
  intro t ht
  have second_ : (inc N.up).eval (extend v t)=(inc N).eval v:=by
    change N.up.eval (extend v t)+1=N.eval v+1;rw [Term.lifted]
  rw [←second_]
  apply any_results
  intro k _
  let env:=extend (extend v t) k
  have time : ((Term.var (Fin.last d)).up).eval env=t:=by simp only [env,Term.lifted,Term.eval,extend,Fin.lastCases_last]
  have ordinal : (Term.var (Fin.last (d+1))).eval env=k:=by simp only [env,Term.eval,extend,Fin.lastCases_last]
  have bound:t≤(postorder s).length:=by rw [count] at ht;omega
  have raised (A : Term d):A.up.up.eval env=A.eval v:=by simp only [env,Term.lifted]
  exact (by simpa only [raised,time,ordinal] using
    (atom_result src.up.up b.up.up N.up.up w.up.up i.up.up j.up.up ((Term.var (Fin.last d)).up)
      (.var (Fin.last (d+1))) pin env m (postorder s) dst (by simpa only [raised] using file)
      (by rw [raised,len]) (by rw [time];exact bound)))

def channel : ℕ→Pin | 0=>.tag .leaf | 1=>.tag .edge | 2=>.tag .lift | 3=>.tag .join | 4=>.child | 5=>.parent | _=>.slot

def pick (h : Term d) (f : Pin→Formula d) : Formula d:=
  whenEq h (.constant 0) (f (.tag .leaf)) (whenEq h (.constant 1) (f (.tag .edge))
    (whenEq h (.constant 2) (f (.tag .lift)) (whenEq h (.constant 3) (f (.tag .join))
    (whenEq h (.constant 4) (f .child) (whenEq h (.constant 5) (f .parent) (f .slot))))))

theorem picked_channel (h : Term d) (f : Pin→Formula d) (v : Fin d→ℕ) (m : ℤ→Bool) (dst : ℕ) (g : Pin→Bool)
    (all_ : ∀p,(f p).Yields v m dst (g p)) : (pick h f).Yields v m dst (g (channel (h.eval v))):=by
  have nodes:=lift_eq h (.constant 0) _ _ (all_ (.tag .leaf))
    (lift_eq h (.constant 1) _ _ (all_ (.tag .edge))
      (lift_eq h (.constant 2) _ _ (all_ (.tag .lift))
        (lift_eq h (.constant 3) _ _ (all_ (.tag .join))
          (lift_eq h (.constant 4) _ _ (all_ .child) (lift_eq h (.constant 5) _ _ (all_ .parent) (all_ .slot))))))
  have same (n : ℕ) : (if n=0 then g (.tag .leaf) else if n=1 then g (.tag .edge) else if n=2 then g (.tag .lift)
      else if n=3 then g (.tag .join) else if n=4 then g .child else if n=5 then g .parent else g .slot)=g (channel n):=by
    rcases n with _|n; rfl
    rcases n with _|n; rfl
    rcases n with _|n; rfl
    rcases n with _|n; rfl
    rcases n with _|n; rfl
    rcases n with _|n <;> rfl
  simpa only [Term.eval,same] using nodes

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand.query_result
