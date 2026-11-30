import Paper7.WordMemoryCachedAIGCarry
import Std.Sat.AIG.RefVecOperator.Map

/-! Bitblasting wordwise NOT preserves the exact AIG and flips each
public reference. This includes its cache and unused declarations. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast
variable {α : Type} [DecidableEq α] [Hashable α]

theorem notLoop (G : AIG α) (i w : ℕ) (cap:i≤w) (acc : G.RefVec i) (src : G.RefVec w)
    (kept:∀j (h:j<i),pin (acc.get j h)=negate (pin (src.get j (by omega)))):
    let r:=AIG.RefVec.map.go G i cap acc src AIG.mkNotCached
    r.aig=G ∧ ∀j (h:j<w),pin (r.vec.get j h)=negate (pin (src.get j h)):=by
  by_cases live:i<w
  · let next_:=(acc.push (src.get i live).not)
    have step_:AIG.RefVec.map.go G i cap acc src AIG.mkNotCached=AIG.RefVec.map.go G (i+1) (by omega) next_ src AIG.mkNotCached:=by
      rw [AIG.RefVec.map.go,dif_pos live];rfl
    have old (j : ℕ) (hj:j<i+1):pin (next_.get j hj)=negate (pin (src.get j (by omega))):=by
      by_cases eq:j=i
      · subst j;rw [show next_.get i hj=(src.get i live).not by exact AIG.RefVec.get_push_ref_eq ..];exact negative ..
      · rw [show next_.get j hj=acc.get j (by omega) by exact AIG.RefVec.get_push_ref_lt ..];exact kept .. 
    rw [step_];exact notLoop G (i+1) w (by omega) next_ src old
  · have eq:i=w:=by omega
    subst w
    have step_:AIG.RefVec.map.go G i cap acc src AIG.mkNotCached=⟨G,acc⟩:=by
      rw [AIG.RefVec.map.go,dif_neg (Nat.lt_irrefl i)]
    rw [step_];exact ⟨rfl,kept⟩
termination_by w-i

theorem not_vector (G : AIG α) (v : G.RefVec w):
    (blastNot G v).aig=G ∧ ∀i (h:i<w),pin ((blastNot G v).vec.get i h)=negate (pin (v.get i h)):=by
  exact notLoop G 0 w (Nat.zero_le _) _ v (by intro j h;omega)

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.not_vector
