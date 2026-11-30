import Paper7.AlgebraBridgeOrdinaryGraphOps

/-! One ordinary machine splits vertex zero of an actual positive-size
adjacency matrix. It emits every entry and charges both index remainders. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.SplitFile
open NativeDfsControl NativeDfsControl.Files PermissionBridgeOrdinary MainUniform.Numbers
open scoped Classical

structure Input where
  G:GraphFile
  positive:0<G.n

def raw (p:Input):Word:=p.G.raw
def oldAt (p:Input) (i:Fin (p.G.n+1)):Fin p.G.n:=⟨i.val%p.G.n,Nat.mod_lt _ p.positive⟩
def output (p:Input):GraphFile:=⟨p.G.n+1,fun i j=>
  decide (i.val<p.G.n) && decide (j.val≠0) && p.G.edge (oldAt p i) (oldAt p j)⟩

theorem original:Computes raw (fun p=>(output p).raw):=by
  have dim:N raw (fun p=>p.G.n):=(copy raw).computes.first
  apply GraphFile.write raw output (plus dim (const raw 1))
  let A:=Σp:Input,Fin (p.G.n+1)×Fin (p.G.n+1)
  let ctx:=fun p:A=>pair (raw p.1) (pair (tally p.2.1.val) (tally p.2.2.val))
  have src:Computes ctx (fun p=>p.1.G.raw):=(copy ctx).computes.first
  have n:N ctx (fun p=>p.1.G.n):=src.first
  have row:N ctx (fun p=>p.2.1.val):=(copy ctx).computes.second.first
  have col:N ctx (fun p=>p.2.2.val):=(copy ctx).computes.second.second
  have previous:=GraphFile.read_edge ctx (fun p=>p.1.G) src
    (fun p=>oldAt p.1 p.2.1) (fun p=>oldAt p.1 p.2.2)
    (rem_ row n (fun p=>p.1.positive)) (rem_ col n (fun p=>p.1.positive))
  have nonzero:Computes ctx (fun p=>[decide (p.2.2.val≠0)]):=
    (negate (equals col (const ctx 0))).congr (fun p=>by
      by_cases h:p.2.2.val=0 <;>simp [h])
  exact and_ (and_ (lt_ row n) nonzero) previous

theorem old_old (p:Input) (i j:Fin p.G.n):
    (output p).edge i.castSucc j.castSucc=(decide (j.val≠0) && p.G.edge i j):=by
  have previous (x:Fin p.G.n):oldAt p x.castSucc=x:=Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simp only [output,Fin.coe_castSucc,decide_eq_true i.isLt,Bool.true_and,previous]

theorem old_finish (p:Input) (i:Fin p.G.n):
    (output p).edge i.castSucc (Fin.last p.G.n)=p.G.edge i ⟨0,p.positive⟩:=by
  have previous:oldAt p i.castSucc=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have last:oldAt p (Fin.last p.G.n)=⟨0,p.positive⟩:=Fin.ext (Nat.mod_self _)
  simp only [output,Fin.coe_castSucc,Fin.val_last,decide_eq_true i.isLt,
    decide_eq_true (Nat.ne_of_gt p.positive),Bool.true_and,previous,last]

theorem finish_out (p:Input) (j:Fin (p.G.n+1)):
    (output p).edge (Fin.last p.G.n) j=false:=by
  simp only [output,Fin.val_last,lt_self_iff_false,decide_false,Bool.false_and]

end Paper7.DegreeThreeHamiltonian.SplitFile
#print axioms Paper7.DegreeThreeHamiltonian.SplitFile.original
