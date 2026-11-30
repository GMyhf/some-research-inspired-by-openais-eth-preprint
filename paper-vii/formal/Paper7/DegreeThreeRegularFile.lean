import Paper7.DegreeThreePlaneAddressOriginal
import Paper7.AlgebraBridgeOrdinaryGraphOps

/-! The true matrix is extended by one row and one column. All three
connector indices come from the dimensions in the public occurrence
table. Both coordinate remainders and every emitted Boolean cell
are charged to the same ordinary machine. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular.Matrix
open PlaneDrawing.Numeric PlaneCross NativeDfsControl NativeDfsControl.Files PermissionBridgeOrdinary MainUniform.Numbers
open scoped Classical
abbrev Inp:=Compiler.Input
def old (p:Inp):GraphFile:=(result p.T).allowed
def name (p:Inp) (j:Fin 3):ℕ:=p.n*2+(p.m*12+j.val)
theorem small (p:Inp) (j:Fin 3):name p j<(old p).n:=by
  have count_:=Fintype.card_congr (crossed p.T).vertices
  rw [Fintype.card_fin,Occurrence.size] at count_
  change p.n*2+(p.m*12+j.val)<(crossed p.T).code.n
  have:=j.isLt;omega
def indexed (p:Inp) (i:Fin ((old p).n+1)):Fin (old p).n:=⟨i.val%(old p).n,Nat.mod_lt _ (positive p.T)⟩
def output (p:Inp):GraphFile:=⟨(old p).n+1,fun i j=>
  ((decide (i.val<(old p).n) && decide (j.val<(old p).n)) && (old p).edge (indexed p i) (indexed p j)) ||
    ((decide (i.val=name p 1) && decide (j.val=(old p).n)) ||
      (decide (i.val=(old p).n) && (decide (j.val=name p 0) || decide (j.val=name p 2))))⟩
theorem physical:Computes Compiler.raw (fun p=>(output p).raw):=by
  let s:=Compiler.raw
  have old_:Computes s (fun p=>(old p).raw):=Address.original
  have dim:N s (fun p=>(old p).n):=old_.first
  apply GraphFile.write s output (plus dim (const s 1))
  let T:=Σp:Inp,Fin ((old p).n+1)×Fin ((old p).n+1)
  let src:=fun p:T=>pair (s p.1) (pair (tally p.2.1.val) (tally p.2.2.val))
  have raw:Computes src (s∘Sigma.fst):=(copy src).computes.first
  have prev:=raw.then_ (old_.reindex Sigma.fst)
  have q:N src (fun p=>(old p.1).n):=prev.first
  have n:N src (fun p=>p.1.n):=raw.first;have m:N src (fun p=>p.1.m):=raw.second.first
  have id_ (j:Fin 3):N src (fun p=>name p.1 j):=plus (mul n (const src 2)) (plus (mul m (const src 12)) (const src j.val))
  have u:N src (fun p=>p.2.1.val):=(copy src).computes.second.first
  have v:N src (fun p=>p.2.2.val):=(copy src).computes.second.second
  have entry:=GraphFile.read_edge src (fun p=>old p.1) prev (fun p=>indexed p.1 p.2.1) (fun p=>indexed p.1 p.2.2)
    (rem_ u q (fun p=>positive p.1.T)) (rem_ v q (fun p=>positive p.1.T))
  exact or_ (and_ (and_ (lt_ u q) (lt_ v q)) entry)
    (or_ (and_ (equals u (id_ 1)) (equals v q)) (and_ (equals u q) (or_ (equals v (id_ 0)) (equals v (id_ 2)))))
theorem index (p:Inp) (v:Fin (old p).n):indexed p v.castSucc=v:=Fin.ext (Nat.mod_eq_of_lt v.isLt)
theorem old_old (p:Inp) (u v:Fin (old p).n):(output p).edge u.castSucc v.castSucc=(old p).edge u v:=by
  simp only [output,Fin.coe_castSucc,decide_eq_true u.isLt,decide_eq_true v.isLt,
    decide_eq_false (Nat.ne_of_lt u.isLt),decide_eq_false (Nat.ne_of_lt v.isLt),index,Bool.true_and,Bool.and_false,Bool.false_and,Bool.or_false]
theorem old_last (p:Inp) (u:Fin (old p).n):(output p).edge u.castSucc (Fin.last (old p).n)=decide (u.val=name p 1):=by
  simp [output,u.isLt,Nat.ne_of_lt u.isLt]
theorem last_old (p:Inp) (u:Fin (old p).n):(output p).edge (Fin.last (old p).n) u.castSucc=(decide (u.val=name p 0) || decide (u.val=name p 2)):=by
  simp [output,u.isLt,Nat.ne_of_lt u.isLt]
theorem last_last (p:Inp):(output p).edge (Fin.last (old p).n) (Fin.last (old p).n)=false:=by
  simp [output,Nat.ne_of_gt (small p 0),Nat.ne_of_gt (small p 1),Nat.ne_of_gt (small p 2)]
end Paper7.DegreeThreeHamiltonian.Regular.Matrix
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.physical
