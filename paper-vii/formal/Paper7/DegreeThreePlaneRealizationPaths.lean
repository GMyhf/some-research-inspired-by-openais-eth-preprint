import Paper7.DegreeThreePlaneRealizationState

/-! The directed skeleton walks of every named graph edge give actual
finite paths with only temporary seam points in their interiors. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open OuterSkeleton Mesh PlaneCross
open scoped Classical
variable {n m q k:ℕ} {a b:Site n m q k} {R:Site n m q k→Site n m q k→Prop}
theorem path_of_walk (h:Walk R a b):Nonempty (Corridor.Path R Site.temporary a b):=by
  induction h with
  | @one a b edge=>
    refine ⟨⟨1,by decide,(fun i=>if i=0 then a else b),if_pos rfl,if_neg (by decide),?_,?_⟩⟩
    · intro i lt;have eq:i=0:=by omega
      subst i;exact edge
    · intro i hi lt;omega
  | @via a u b edge temp _ ih=>
    obtain ⟨P⟩:=ih
    let pts:ℕ→Site n m q k
      | 0=>a
      | i+1=>P.point i
    refine ⟨⟨P.length+1,by omega,pts,rfl,P.tail,?_,?_⟩⟩
    · intro i hi;cases i with
      | zero=>change R a (P.point 0);rw [P.head];exact edge
      | succ i=>exact P.step i (by omega)
    · intro i pos hi;cases i with
      | zero=>omega
      | succ i=>
        cases i with
        | zero=>change (P.point 0).temporary;rw [P.head];exact temp
        | succ i=>exact P.interior _ (Nat.succ_pos _) (by omega)
variable {p:PlaneCross.Address.Input}
def State.wires {k:ℕ} {ps:List (Gate p)} {s:Growing.State (setup p) ps} {ids tail}
    (S:State p (3*p.m) k s ids tail) (live:p.T.Live) (finish:∀i r,arrives r (tail i r) (.half true i r)):
    Corridor.Wires s.net.G (Step p.T) Site.temporary where
  vertex:=S.pos
  permanent:=S.permanent
  path e:=Classical.choice (path_of_walk (S.complete live finish e))
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.State.wires

