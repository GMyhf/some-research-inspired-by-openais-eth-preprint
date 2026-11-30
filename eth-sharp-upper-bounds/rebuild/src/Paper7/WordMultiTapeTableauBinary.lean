import Paper7.WordMultiTapeTableauRawInput
import Paper7.WordMultiTapeTableauCheck

/-! The initial state row is part of the uniform circuit generator.
Only the original unpadded data bits are read by its expressions. -/
namespace Paper7.WordSimulation.MultiTape.UniformTableau
open BooleanTree CounterCode.Stmt.Emitter

def initialColumns (r : Fin q→Bool) (k : ℕ) (n T W : Term d):=
  columns q k 2 n W (fun i=>.fixed (r i)) (inputLane n.up T.up (.var (Fin.last d)))

theorem raw_values (ctrl : Fin q→Bool) (n T pos : Term d) (v : Fin d→ℕ) (nn tt : ℕ)
    (nval : n.eval v=nn) (tval : T.eval v=tt) (W : ℕ) (i : Fin W) (at_ : pos.eval v=i.val)
    (l : Lane k 2) (bits : Fin nn→Bool) (m : ℤ→Bool) (raw : ∀j,m (j.val:ℕ)=bits j) :
    (inputLane n T pos l).value v m=pin (-(tt:ℤ)) (initial (binaryStart ctrl k nn) bits) (.inr (l,i)):=by
  subst nn;subst tt;exact input_value ctrl n T pos v W i at_ l bits m raw

theorem checked_input (M : Machine q k 2) (control : Fin q→Bool) (n T W : Term d) (v : Fin d→ℕ)
    (bits : Fin (n.eval v)→Bool) :
    let m:=model M (initial (binaryStart control k (n.eval v)) bits) (-(T.eval v:ℤ)) bits (W.eval v)
    ∀a∈(initialColumns control k n T W).tasks v,correctAt m a:=by
  let w:=W.eval v
  let S:=initial (binaryStart control k (n.eval v)) bits
  let o:= -(T.eval v:ℤ)
  let m:=model M S o bits w
  have source (i : Fin (n.eval v)) : m i.val=bits i:=indexed M S o bits w (.inl i)
  apply column_tasks
  · intro i;have tar:=col_model M S o bits w 0 (.inl i)
    simp only [reg_loc,rowBase,Nat.zero_mul,Nat.add_zero,MultiTape.run] at tar
    exact ⟨trivial,tar.symm⟩
  · intro l i
    let ev:=extend v i.val
    have eq : (Term.var (Fin.last d)).eval ev=i.val:=by simp [ev,Term.eval,extend]
    have nval : n.up.eval ev=n.eval v:=Term.lifted ..
    have tval : T.up.eval ev=T.eval v:=Term.lifted ..
    have tar:=col_model M S o bits w 0 (.inr (l,i))
    simp only [lane_loc,rowBase,Nat.zero_mul,Nat.add_zero,MultiTape.run] at tar
    have val:=raw_values control n.up T.up _ ev _ _ nval tval w i eq l bits m source
    have safe:=input_safe n.up T.up (.var (Fin.last d)) ev l
    have le : n.up.eval ev≤laneLoc q (n.eval v) w l i.val:=by rw [nval];exact Nat.le_add_right ..
    exact ⟨Expr.increase _ le safe,val.trans tar.symm⟩

end Paper7.WordSimulation.MultiTape.UniformTableau
#print axioms Paper7.WordSimulation.MultiTape.UniformTableau.checked_input
