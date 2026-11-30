import Paper7.AlgebraPermissionExposedBucketEndpoint
import Paper7.AlgebraPermissionExposedVerdictGrid
import Paper7.AlgebraPermissionExposedPackingFile

/-! Assemble, from the original compact source, both full one-hot
endpoint rows at every chronological incidence. The output is exactly
the table consumed by the deterministic first-fit seat allocator. -/
namespace Paper7.PermissionExposedEndpointTable
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedVariableTest
  PermissionExposedFirstFit PermissionExposedBucketEndpoint PermissionDiagonalOrder
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  CircuitLanguages.Preparation ResidueVerdict PermissionExposedBlockRun
open scoped Classical

def grid (H Q b:Term d):Cuboid.Grid d:=⟨b,H,.constant 2,Q⟩
def one (side:Bool) (B M L N X H Q b:Term d):Family (d+3):=
  bins side B.up.up.up M.up.up.up L.up.up.up N.up.up.up X.up.up.up (Cuboid.tick d) Q.up.up.up
    (Cuboid.column d) (grid H Q b).dest
def body (B M L N X H Q b:Term d):Family (d+3):=
  .branch (Cuboid.level d) (.constant 0) (one false B M L N X H Q b) (one true B M L N X H Q b)
def family (B M L N X H Q b:Term d):Family d:=PermissionExposedVerdictGrid.program (grid H Q b) (body B M L N X H Q b)

theorem computed {n q:ℕ} [NeZero q] (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (raw:ℤ→Bool) (known:Known F raw)
    (B M L N X H Q b:Term d) (v:Fin d→ℕ)
    (bb:B.eval v=width n F.length) (mm:M.eval v=F.length) (ll:L.eval v=(write F).length) (nn:X.eval v=n)
    (hh:H.eval v=total F) (qq:Q.eval v=q) (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v)
    (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v) (small:n≤N.eval v) (after:N.eval v≤b.eval v):
    Provides (N.eval v) (b.eval v) (H.eval v*(2*q)) (family B M L N X H Q b) v raw
      (PermissionExposedPackingFile.bit (endpoint F (q:=q))):=by
  let g:=grid H Q b;let es:=endpoint F (q:=q);let bits:=PermissionExposedPackingFile.bit es
  have law:=PermissionExposedVerdictGrid.computed (N.eval v) g (body B M L N X H Q b) v raw bits after (by
    intro t ht a ha r hr
    let i:Fin (total F):=⟨t,ht.trans_eq hh⟩
    let j:Fin q:=⟨r,hr.trans_eq qq⟩
    let side:=decide (a=1)
    have ar:a<2:=ha
    have av:a=side.toNat:=by rcases (show a=0 ∨ a=1 by omega) with eq|eq <;>simp [side,eq]
    let w:=Cuboid.env v t a r
    have tv:(Cuboid.tick d).eval w=t:=(Cuboid.selections ..).1
    have al:(Cuboid.level d).eval w=a:=(Cuboid.selections ..).2.1
    have rv:(Cuboid.column d).eval w=r:=(Cuboid.selections ..).2.2
    have src:(grid H Q b).dest.eval w=Cuboid.index (b.eval v) 2 q t a r:=by
      rw [Cuboid.destination];change Cuboid.index (b.eval v) 2 (Q.eval v) t a r=_;rw [qq]
    have approx:Cuboid.index 0 2 q t a r=PermissionExposedPackingBits.data 0 q t side.toNat r:=by
      simp only [Cuboid.index,PermissionExposedPackingBits.data,Nat.zero_add,av];ring
    have val_:bits (Cuboid.index 0 2 q t a r)=decide (j=PermissionExposedFirstFit.owner (es t) side):=by
      rw [approx];exact PermissionExposedPackingFile.data_bit es t side j
    have nv:N.up.up.up.eval w=N.eval v:=Cuboid.raised ..
    have valid:=PermissionExposedBucketEndpoint.computed F three raw known side B.up.up.up M.up.up.up L.up.up.up N.up.up.up X.up.up.up
      (Cuboid.tick d) Q.up.up.up (Cuboid.column d) (grid H Q b).dest w i j
      ((Cuboid.raised ..).trans bb) ((Cuboid.raised ..).trans mm) ((Cuboid.raised ..).trans ll) ((Cuboid.raised ..).trans nn)
      tv ((Cuboid.raised ..).trans qq) rv (by rwa [Cuboid.raised,nv]) (by rwa [Cuboid.raised,Cuboid.raised,nv])
      (by rwa [nv]) (by rw [nv,src];unfold Cuboid.index;omega)
    have branch_:(body B M L N X H Q b).rows w=(one side B M L N X H Q b).rows w:=by
      simp only [body,Family.rows,al,Term.eval]
      rcases (show a=0 ∨ a=1 by omega) with eq|eq <;>simp [side,eq]
    have qv:g.width.eval v=q:=qq
    rw [qv,show g.levels.eval v=2 from rfl,val_]
    intro m prefix_
    change let out:=rows 0 m ((body B M L N X H Q b).rows w); out (g.dest.eval w)=_ ∧ _
    rw [branch_];exact valid m (nv ▸ prefix_))
  have size_:g.times.eval v*(g.levels.eval v*g.width.eval v)=H.eval v*(2*q):=by change H.eval v*(2*Q.eval v)=_;rw [qq]
  rwa [size_] at law

#print axioms computed
end Paper7.PermissionExposedEndpointTable
