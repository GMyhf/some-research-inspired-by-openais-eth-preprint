import Paper7.MainUniformNodeTerms

/-! The completed signed polynomial at each node is the original quotient
jet coordinatewise, with exactly one summand per admissible correction. -/
noncomputable section
namespace Paper7.MainUniform.NodeTerms.Node
open Postfix JetCompilation JetTerms Scope GroupTerms ScanLayout MainGroups MainReconstruction Polynomial
open scoped BigOperators Polynomial
variable {S:Type} [CommRing S] [Algebra ℚ S]

def L (p:Node):=layout p.c p.lo p.k p.t
def rowPoly (p:Node):=ScanLayout.rows p.c p.lo p.k MainLayout.node
def value (p:Node) (x:ℕ→S):S[X]:=∑E∈Finset.univ.filter (fun E:Finset (Fin p.c.V)=>E.card≤p.q),
  ∑D∈E.powerset,C ((-1:S)^D.card)*MainGroups.scan p.L p.rowPoly (MainLayout.node p.t) p.d.formula (p.d.weight x) E (E\D)

theorem sign_value (p:Node) (x:ℕ→S) (i:Fin p.table.C):Same p.d.J (meaning p.d.W x (p.sign i)) (C ((-1:S)^(p.correction i).D.card)):=by
  rw [←Corrections.Table.signed (p.correction i),sign]
  split
  · simpa only [Int.cast_neg,Int.cast_one] using scalar_eval (J:=p.d.J) p.d.W (-1) x p.width (by decide)
  · simpa only [Int.cast_one] using scalar_eval (J:=p.d.J) p.d.W 1 x p.width (by decide)

theorem exact (p:Node) (x:ℕ→S):Same p.d.J (meaning p.d.W x p.term_) (p.value x):=by
  let f:=fun (E D:Finset (Fin p.c.V))=>C ((-1:S)^D.card)*MainGroups.scan p.L p.rowPoly (MainLayout.node p.t) p.d.formula (p.d.weight x) E (E\D)
  have ea (i:Fin p.table.C):Same p.d.J (meaning p.d.W x (p.summand i)) (f (p.correction i).E (p.correction i).D):=
    (p.sign_value x i).mul ((p.scan i).exact x)
  have z:Same p.d.J (meaning p.d.W x (scalar p.d.J p.d.W 0)) 0:=by
    simpa only [Int.cast_zero,map_zero] using scalar_eval (J:=p.d.J) p.d.W 0 x p.width (by decide)
  have output:=folded_sum p.d.W x (scalar _ p.d.W 0) p.summand (fun i=>f (p.correction i).E (p.correction i).D) z ea
  have tag:(∑i:Fin p.table.C,f (p.correction i).E (p.correction i).D)=p.value x:=p.table.sum f
  rwa [←tag]

def quotient (p:Node) (x:ℕ→S):Jet S (p.q+1):=MainReconstruction.node p.L p.q p.rowPoly (MainLayout.node p.t) p.d.formula (p.d.weight x)
theorem quot_eq (p:Node) (x:ℕ→S):p.quotient x=takeJet (p.q+1) (p.value x):=by
  have ok:=ScanLayout.valid p.c p.lo p.k MainLayout.node (fun t=>by dsimp [MainLayout.node];positivity) p.t
  simp only [quotient,MainReconstruction.node,value,map_sum,map_mul,run_eq p.L _ p.rowPoly (MainLayout.node p.t) ok]
theorem coefficients (p:Node) (x:ℕ→S) (j:Fin (p.q+1)):
    (meaning p.d.W x p.term_).coeff j.val=readJet (p.q+1) j (p.quotient x):=by
  rw [quot_eq,read_take];exact p.exact x (j.cast p.orders.symm)
theorem valid_ (B m:ℕ) (p:Node) (ports:∀v b,LeafOK B p.d.W m (p.d.marker v b)):valid B p.d.W m p.term_:=by
  apply fold_ok _ _ _ _ _ _ (scalar_ok _ _ _ p.width 0)
  intro t h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  constructor
  · unfold sign;split <;>exact scalar_ok _ _ _ p.width _
  · exact (p.scan i).valid_ B m ports
end Paper7.MainUniform.NodeTerms.Node
#print axioms Paper7.MainUniform.NodeTerms.Node.coefficients
#print axioms Paper7.MainUniform.NodeTerms.Node.valid_
