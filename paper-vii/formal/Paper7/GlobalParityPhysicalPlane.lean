import Paper7.AlgebraPermissionModulusPredicate
import Paper7.AlgebraPermissionExposedGrid4

/-! Four chronological counter loops may use an actual bounded XOR fold
for each cell. Evaluation reads the earlier prefix and returns a new
prefix one bit longer, from arbitrary original work-tape contents. -/
namespace Paper7.GlobalParityPhysicalPlane
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open PermissionExposedGrid4 PermissionModulusPredicate CircuitLanguages.Preparation.ResidueVerdict
def program (g:Grid d) (f:Test (d+4)):Family d:=.each g.times (.each g.levels.up
  (.each g.cols.up.up (.each g.width.up.up.up (f.program (site g)))))
theorem scan (code:ℕ→List Row) (ref_:ℤ→Bool) (a step n:ℕ)
    (ok:∀i,i<n→∀m,agree (a+i*step) m ref_→agree (a+(i+1)*step) (rows 0 m (code i)) ref_)
    (m:ℤ→Bool) (init:agree a m ref_):agree (a+n*step) (rows 0 m ((List.range n).flatMap code)) ref_:=by
  induction n with
  | zero=>simpa [rows] using init
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    exact ok n (by omega) _ (ih (fun i hi=>ok i (by omega)))
theorem cell (p:Test d) (b:Term d) (v:Fin d→ℕ) (ref_:ℤ→Bool)
    (safe:p.safe v (b.eval v)) (val:p.value v ref_=ref_ (b.eval v)) (m:ℤ→Bool)
    (init:agree (b.eval v) m ref_):agree (b.eval v+1) (rows 0 m ((p.program b).rows v)) ref_:=by
  obtain ⟨yes,old⟩:=p.exec b v ref_ (b.eval v) le_rfl safe m init
  intro i hi;by_cases h:i=b.eval v
  · subst i;exact yes.trans val
  · have lt:i<b.eval v:=by omega
    exact (old i lt).trans (init i lt)
def cost (g:Grid d) (v:Fin d→ℕ):=g.base.eval v+g.times.eval v*(g.levels.eval v*(g.cols.eval v*g.width.eval v))
theorem all_ (g:Grid d) (p:Test (d+4)) (v:Fin d→ℕ) (ref_ m:ℤ→Bool) (init:agree (g.base.eval v) m ref_)
    (one:∀i<g.times.eval v,∀h<g.levels.eval v,∀c<g.cols.eval v,∀t<g.width.eval v,
      let u:=env v i h c t;let dst:=(site g).eval u
      p.safe u dst ∧ p.value u ref_=ref_ dst):agree (cost g v) (rows 0 m ((program g p).rows v)) ref_:=by
  let a:=g.base.eval v;let H:=g.levels.eval v;let C:=g.cols.eval v;let W:=g.width.eval v
  simp only [program,Family.rows,Term.lifted]
  apply scan _ ref_ a (H*(C*W)) _ _ m init
  intro i hi m0 h0
  have tail0:a+(i+1)*(H*(C*W))=a+i*(H*(C*W))+H*(C*W):=by ring
  rw [tail0];apply scan _ ref_ _ (C*W) _ _ m0 h0;intro h hh m1 h1
  have tail1:a+i*(H*(C*W))+(h+1)*(C*W)=a+i*(H*(C*W))+h*(C*W)+C*W:=by ring
  rw [tail1];apply scan _ ref_ _ W _ _ m1 h1;intro c hc m2 h2
  have tail2:a+i*(H*(C*W))+h*(C*W)+(c+1)*W=a+i*(H*(C*W))+h*(C*W)+c*W+W*1:=by ring
  rw [tail2];apply scan _ ref_ _ 1 _ _ m2 h2;intro t ht m3 h3
  obtain ⟨sf,va⟩:=one i hi h hh c hc t ht
  have write_:=cell p (site g) (env v i h c t) ref_ sf va m3
  rw [destination] at write_
  exact (by simpa only [index,Nat.mul_one,Nat.add_assoc] using write_ (by simpa only [index,Nat.mul_one] using h3))
#print axioms all_
end Paper7.GlobalParityPhysicalPlane
