import CP131.DiagonalPublicProgram
import Paper7.NativeFamilyAddressBounds

namespace Paper7.CP131.DiagonalPublicProgram
open WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeFamilyBounds

def Op.fee : Op k→Fee
  | .divide a _ _ | .bitWidth a => termFee a
  | .power _ => .input

def Op.HasPower (v : Fin k→Nat) (X : Nat) : Op k→Prop
  | .power q => 2^q.eval v≤X
  | _ => True

def Program.HasPowers (v : Fin k→Nat) (X : Nat) : Program k→Prop
  | .emit _ => True
  | .bind op p => op.HasPower v X ∧ p.HasPowers (extend v (op.value v)) X

def totals : List Fee→Fee
  | [] => .fixed 1
  | t::ts => .add t (totals ts)

private theorem contains {a:Fee} {fs:List Fee} (mem : a∈fs) (n:Nat) : a.eval n≤(totals fs).eval n := by
  induction fs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with same|later
    · subst a;exact Nat.le_add_right ..
    · exact (ih later).trans (Nat.le_add_left ..)

def Program.fee : Program k→Fee
  | .emit fields => totals (List.ofFn (fun i=>termFee (fields i)))
  | .bind op p => let bigger := Fee.add .input op.fee
                  .add (.add bigger (.fixed 1)) (bigger.subst p.fee)

theorem fitsLarger (p : Program k) (v : Fin k→Nat) (a b : Nat) (lo : a≤b) (prev : p.Fits a v) : p.Fits b v := by
  induction p with
  | emit fields => exact fun j=>(prev j).trans lo
  | bind op p ih => exact ⟨prev.1.trans_le lo,ih _ prev.2⟩

private theorem powerLarger (p : Program k) (v : Fin k→Nat) (a b : Nat) (lo : a≤b) (prev : p.HasPowers v a) : p.HasPowers v b := by
  induction p with
  | emit => trivial
  | bind op p ih =>
    refine ⟨?_,ih _ prev.2⟩
    cases op with
    | power => exact prev.1.trans lo
    | divide => trivial
    | bitWidth => trivial

theorem fitsFee (p : Program k) (v : Fin k→Nat) (X : Nat) (coords : ∀i,v i≤X) (hpow : p.HasPowers v X) :
    p.Fits (p.fee.eval X) v := by
  induction p generalizing X with
  | emit fields =>
    intro i
    exact (term_bound _ _ _ coords).trans
      (contains (fs:=List.ofFn (fun j=>termFee (fields j))) (List.mem_ofFn.mpr ⟨i,rfl⟩) X)
  | bind op p ih =>
    let big := X+op.fee.eval X
    have pay : op.room v≤op.fee.eval X := by
      cases op with
      | divide a d h => exact term_bound a v X coords
      | bitWidth a => exact term_bound a v X coords
      | power => exact hpow.1
    have out : op.value v≤op.room v := by
      cases op with
      | divide => exact Nat.div_le_self ..
      | bitWidth => exact Nat.size_le.mpr Nat.lt_two_pow_self
      | power => rfl
    have lifted : ∀i,extend v (op.value v) i≤big := by
      intro i;refine Fin.lastCases (motive:=fun j=>extend v (op.value v) j≤big) ?_ ?_ i
      · simp only [extend,Fin.lastCases_last];dsimp only [big];omega
      · intro j;simp only [extend,Fin.lastCases_castSucc];exact (coords j).trans (Nat.le_add_right ..)
    have next := ih _ big lifted (powerLarger p _ X big (Nat.le_add_right ..) hpow.2)
    have eq : (Program.bind op p).fee.eval X=big+1+p.fee.eval big := by simp only [Program.fee,Fee.eval,Fee.eval_subst,big]
    rw [eq]
    refine ⟨by dsimp only [big];omega,fitsLarger p _ _ _ (Nat.le_add_left ..) next⟩

end Paper7.CP131.DiagonalPublicProgram
#print axioms Paper7.CP131.DiagonalPublicProgram.fitsFee
