import Paper7.DegreeThreePhysicalBank
import Paper7.DegreeThreeXorGraph
import Paper7.AlgebraBridgeOrdinaryGraphOps

/-! Stable edge slots for successive XOR replacements. Deletion turns
off exactly the selected two slots, preserving their endpoints. Fourteen
fresh slots use the original ordered Bosboom transition tables verbatim. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian
open NativeDfsControl NativeDfsControl.Files PermissionBridgeOrdinary
open scoped Classical
structure PhysicalGraph where
  N:ℕ
  M:ℕ
  L:ℕ
  src:Fin M→Fin N
  dst:Fin M→Fin N
  active:Fin M→Bool
  signal:Fin L→Fin M

namespace PhysicalGraph
def allGraph (G:PhysicalGraph):Graph (Fin G.N) (Fin G.M):=⟨G.src,G.dst⟩
def graph (G:PhysicalGraph):Graph (Fin G.N) {e:Fin G.M//G.active e=true}:=⟨fun e=>G.src e.val,fun e=>G.dst e.val⟩
def raw (G:PhysicalGraph):Word:=
  pair (tally G.N) (pair (tally G.M) (pair (tally G.L)
  (pair (table G.active) (pair (PhysicalBank.raw G.src) (pair (PhysicalBank.raw G.dst) (PhysicalBank.raw G.signal))))))
def allowed (G:PhysicalGraph):GraphFile:=⟨G.N,fun x y=>decide (∃e,G.active e=true ∧ G.src e=x ∧ G.dst e=y)⟩
def Sound (G:PhysicalGraph):Prop:=Function.Injective G.signal ∧ ∀l,G.active (G.signal l)=true

structure Job where
  G:PhysicalGraph
  u:Fin G.L
  v:Fin G.L
  distinct:G.signal u≠G.signal v

namespace Job
def raw (p:Job):Word:=pair p.G.raw (pair (tally p.u.val) (tally p.v.val))
def a (p:Job):Fin p.G.M:=p.G.signal p.u
def b (p:Job):Fin p.G.M:=p.G.signal p.v

def srcSum (p:Job):Fin p.G.M ⊕ Fin 14→Fin p.G.N ⊕ Fin 8:=
  Sum.elim (fun e=>.inl (p.G.src e)) (XorGraph.source p.G.allGraph p.a p.b)
def dstSum (p:Job):Fin p.G.M ⊕ Fin 14→Fin p.G.N ⊕ Fin 8:=
  Sum.elim (fun e=>.inl (p.G.dst e)) (XorGraph.target p.G.allGraph p.a p.b)
def enabled (p:Job):Fin p.G.M⊕Fin 14→Bool:=
  Sum.elim (fun e=>p.G.active e && decide (e≠p.a) && decide (e≠p.b)) (fun _=>true)
def signalSum (p:Job) (l:Fin p.G.L):Fin p.G.M⊕Fin 14:=
  if p.G.signal l=p.a then .inr 7 else if p.G.signal l=p.b then .inr 10 else .inl (p.G.signal l)
def update (p:Job):PhysicalGraph where
  N:=p.G.N+8
  M:=p.G.M+14
  L:=p.G.L
  src:=fun e=>finSumFinEquiv (p.srcSum (finSumFinEquiv.symm e))
  dst:=fun e=>finSumFinEquiv (p.dstSum (finSumFinEquiv.symm e))
  active:=fun e=>p.enabled (finSumFinEquiv.symm e)
  signal:=fun l=>finSumFinEquiv (p.signalSum l)

theorem retained (p:Job) (e:Fin p.G.M):
    let k:=finSumFinEquiv (Sum.inl (β:=Fin 14) e)
    p.update.src k=finSumFinEquiv (.inl (p.G.src e)) ∧
    p.update.dst k=finSumFinEquiv (.inl (p.G.dst e)) ∧
    p.update.active k=(p.G.active e && decide (e≠p.a) && decide (e≠p.b)):=by
  simp only [update,srcSum,dstSum,enabled,Equiv.symm_apply_apply,Sum.elim_inl,and_self]

theorem fresh (p:Job) (j:Fin 14):
    let k:=finSumFinEquiv (Sum.inr (α:=Fin p.G.M) j)
    p.update.src k=finSumFinEquiv (XorGraph.source p.G.allGraph p.a p.b j) ∧
    p.update.dst k=finSumFinEquiv (XorGraph.target p.G.allGraph p.a p.b j) ∧ p.update.active k=true:=by
  simp only [update,srcSum,dstSum,enabled,Equiv.symm_apply_apply,Sum.elim_inr,and_self]

theorem signals (p:Job):
    p.update.signal p.u=finSumFinEquiv (Sum.inr (7:Fin 14)) ∧
      p.update.signal p.v=finSumFinEquiv (Sum.inr (10:Fin 14)):=by
  simp [update,signalSum,a,b,p.distinct.symm]

end Job
end PhysicalGraph
end Paper7.DegreeThreeHamiltonian
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job.fresh
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job.signals
