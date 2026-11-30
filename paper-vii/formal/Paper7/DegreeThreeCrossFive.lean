import Paper7.DegreeThreeCrossLinks

/-! After installing all five actual eight-vertex XOR expansions, the
four parallel choices are uniquely determined by the incoming transverse
signal. This is a named-tour equivalence for arbitrary surrounding graphs. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Five
open Series
open scoped Classical
variable {L:Type} (W:Wired L) (track:ℕ→L) (R:Result W track 4) (t b:L)
abbrev Old:={z:W.G.Tour//XorGraph.Exclusive W.G (W.signal t) (W.signal b) z}
def paint (z:W.G.Tour):Fin 4→Bool:=fun _=> !(bit z (W.signal t))
theorem opposite (x y:Bool):(x≠y)↔y=(!x):=by cases x <;>cases y <;>decide
theorem boundary (z:W.G.Tour):XorGraph.Exclusive W.G (W.signal t) (W.signal b) z↔
    bit z (W.signal b)=(!(bit z (W.signal t))):=(xor_ ..).trans (opposite ..)

def exactly:Old W t b≃{z:W.G.Tour×(Fin 4→Bool)//(deck W track 4).Accepts (pairs t b) (R.tours z)} where
  toFun x:=⟨(x.val,paint W t x.val),(characterized W track R _ _ _).mpr ⟨(boundary W t b x.val).mp x.property,rfl⟩⟩
  invFun z:=⟨z.val.1,(boundary W t b _).mpr ((characterized W track R _ _ _).mp z.property).1⟩
  left_inv _:=rfl
  right_inv z:=by
    apply Subtype.ext
    exact Prod.ext rfl ((characterized W track R _ _ _).mp z.property).2.symm

def assigned (x:Old W t b):(deck W track 4).Solutions (pairs t b):=
  ⟨R.tours (x.val,paint W t x.val),(exactly W track R t b x).property⟩
def assignedEquiv:Old W t b≃(deck W track 4).Solutions (pairs t b):=
  (exactly W track R t b).trans (Equiv.subtypeEquiv R.tours (fun _=>Iff.rfl))
def output:Wired (Labels L 4):=(deck W track 4).compile (pairs t b)
def solved:Old W t b≃(output W track t b).G.Tour:=
  (assignedEquiv W track R t b).trans ((deck W track 4).compileEquiv (pairs t b))

theorem all_labels (x:Old W t b) (l:L):
    ((solved W track R t b) x).Uses ((output W track t b).signal (keep 4 l)) ↔ x.val.Uses (W.signal l):=
  ((deck W track 4).compiled_signal (pairs t b) (assigned W track R t b x) (keep 4 l)).trans (R.old _ l)

theorem all_colors (x:Old W t b) (j:Fin 4) (upper:Bool):
    ((solved W track R t b) x).Uses ((output W track t b).signal (shade 4 j upper)) ↔
      (!(bit x.val (W.signal t)))=upper:=
  ((deck W track 4).compiled_signal (pairs t b) (assigned W track R t b x) (shade 4 j upper)).trans (R.color _ j upper)
end Paper7.DegreeThreeHamiltonian.PlaneCross.Five
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Five.solved
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Five.all_labels
