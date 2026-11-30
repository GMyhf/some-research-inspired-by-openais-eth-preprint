import Paper7.NormalBarrierQuadraticBox
import Paper7.ReadoutWalsh

/-! The graph is chosen before all balanced cuts and all represented
scalars. Its matching and genuine finite interpolation-value list are
computed inside each cut. -/

noncomputable section
namespace Paper7.NormalBarrier.Crossing
open scoped BigOperators
open DNNF ReadoutForster ReadoutSwitches QuadraticVerifier
variable {V:Type} [LinearOrder V] [Fintype V] {G:Graph V} {S:Finset V} {h:ℕ}

structure ParityRep (G:Graph V) (S:Finset V) (h:ℕ) where
  rows : (S→Bool)→Fin h→ℝ
  columns : (↥(Sᶜ:Finset V)→Bool)→Fin h→ℝ
  decode : ℝ→Bool
  correct : ∀x:V→Bool,decode (∑j,rows (fun v => x v.val) j*columns (fun v => x v.val) j)=decide (quadratic G x≠0)

def Matching.values (M:Matching G S) (x:X (Fintype.card M.edges)) (p:M.edges) :=
  decide (x ((Fintype.equivFin M.edges) p)≠0)

theorem bit_value (x:F) : bit (decide (x≠0))=x := by decide +revert

theorem Matching.dot_box (M:Matching G S) (x y:X (Fintype.card M.edges)) :
    quadratic G (M.box (M.values x) (M.values y) false)=dot x y := by
  rw [M.quadratic_box]
  simp only [Matching.values,bit_value,dot]
  exact Equiv.sum_comp (Fintype.equivFin M.edges) (fun i => x i*y i)

def ParityRep.row (Z:ParityRep G S h) (M:Matching G S) (x:X (Fintype.card M.edges)) :=
  Z.rows (fun v:S => sideTable (fun p => left p.val) (M.values x) false v.val)
def ParityRep.col (Z:ParityRep G S h) (M:Matching G S) (y:X (Fintype.card M.edges)) :=
  Z.columns (fun v:↥(Sᶜ:Finset V) => sideTable (fun p => right p.val) (M.values y) false v.val)

def ParityRep.outputs (Z:ParityRep G S h) (M:Matching G S) :=
  ordered (fun x y => ∑j,Z.row M x j*Z.col M y j)

theorem ParityRep.box_correct (Z:ParityRep G S h) (M:Matching G S) (x y:X (Fintype.card M.edges)) :
    Z.decode (∑j,Z.row M x j*Z.col M y j)=decide (dot x y≠0) := by
  let u := M.box (M.values x) (M.values y) false
  have l : (fun v:S => u v.val)=(fun v:S => sideTable (fun p => left p.val) (M.values x) false v.val) := by
    funext v; simp [u,Matching.box,mix,v.property]
  have b : (fun v:↥(Sᶜ:Finset V) => u v.val)=(fun v:↥(Sᶜ:Finset V) => sideTable (fun p => right p.val) (M.values y) false v.val) := by
    funext v; simp [u,Matching.box,mix,Finset.mem_compl.mp v.property]
  have ok := Z.correct u
  rw [l,b,show quadratic G u=dot x y from M.dot_box x y] at ok
  exact ok

theorem ParityRep.switch_bound (Z:ParityRep G S h) (M:Matching G S) :
    let d := switches Z.decode (Z.outputs M)
    2^M.edges.card≤((h+d).choose d)^2 := by
  simpa [ParityRep.outputs] using walsh_switch_bound (Z.row M) (Z.col M) Z.decode (Z.box_correct M)

theorem switch_family (m:ℕ) (hm:0<m) :
    ∃G:Graph (Fin (4*m)),(∀v,(G.adj v).card≤64) ∧
      ∀S,Balanced (4*m) S→∃M:Matching G S,4*m≤99840*M.edges.card ∧
      ∀(h:ℕ) (Z:ParityRep G S h),let d:=switches Z.decode (Z.outputs M)
        2^M.edges.card≤((h+d).choose d)^2 := by
  obtain ⟨G,deg,all⟩ := family m hm
  refine ⟨G,deg,?_⟩
  intro S bal; obtain ⟨M,big⟩ := all S bal
  exact ⟨M,big,fun _ Z => Z.switch_bound M⟩

end Paper7.NormalBarrier.Crossing

#print axioms Paper7.NormalBarrier.Crossing.switch_family
