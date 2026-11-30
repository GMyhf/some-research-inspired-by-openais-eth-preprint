import Paper7.NativePhysicalObservations
import Paper7.NativeGraphRawFrame
import Paper7.NativeGraphQueryPortion

/-! A finite program selecting derived naturals on the physical dyadic board,
then emitting all eight unary-token fields of a Lucas request. The code uses
only fixed loops, bounded comparisons and genuine tape reads. -/
namespace Paper7.CP131.DiagonalPublicProgram
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open NativeGraphQuery PermissionBarePhysicalField

inductive Op (k : Nat) where
  | divide (arg : Term k) (byPositive : Nat) (pos : 0<byPositive)
  | bitWidth (arg : Term k)
  | power (exp : Term k)

def Op.value (v : Fin k→Nat) : Op k → Nat
  | .divide a b _ => a.eval v/b
  | .bitWidth a => (a.eval v).size
  | .power e => 2^e.eval v

/-- Numbers at most this value suffice for the candidate and board loops. -/
def Op.room (v : Fin k→Nat) : Op k → Nat
  | .divide a _ _ => a.eval v
  | .bitWidth a => a.eval v
  | .power e => 2^e.eval v

def quotient (a x : Term k) (d : Nat) : Rel k :=
  let q := x.times (.constant d)
  .and (.not (.pure_ (less a q))) (.pure_ (less a (q.plus (.constant d))))

def Op.bind (base lim : Term k) (p : Plan (k+1)) : Op k → Plan k
  | .divide a d _ => select_ (quotient a.up index d) p
  | .bitWidth a => chooseWidth base lim a p
  | .power e => choosePower base lim e p

theorem selectedOp (op : Op k) (base lim : Term k) (p : Plan (k+1)) (v : Fin k→Nat)
    (m : Int→Bool) (C : Nat) (grid : Powers m (base.eval v) (lim.eval v) C)
    (small : op.room v<lim.eval v) :
    text_ (lim.eval v) m C (op.bind base lim p) v=text_ (lim.eval v) m C p (extend v (op.value v)) := by
  cases op with
  | divide a d pos =>
    have bounded : a.eval v/d<lim.eval v := (Nat.div_le_self ..).trans_lt small
    apply selected_ _ _ _ _ _ _ _ bounded
    intro i _
    change ((¬(less a.up (index.times (.constant d))).holds (extend v i)) ∧
      (less a.up ((index.times (.constant d)).plus (.constant d))).holds (extend v i)) ↔ i=a.eval v/d
    simp only [less_,Term.lifted,Term.plus,Term.eval,Bin.eval,Term.times_value,index_value]
    constructor
    · rintro ⟨lo,hi⟩;symm;apply Nat.div_eq_of_lt_le (by omega);rwa [Nat.succ_mul]
    · rintro rfl;refine ⟨not_lt_of_ge (Nat.div_mul_le_self ..),?_⟩
      have r := Nat.mod_lt (a.eval v) pos
      have eq := Nat.div_add_mod' (a.eval v) d
      omega
  | bitWidth a => exact choose_width base lim a p v m C grid small
  | power e => exact choose_power base lim e p v m C grid (Nat.lt_two_pow_self.le.trans small.le) small

inductive Program : Nat→Type where
  | emit (fields : Fin 8→Term k) : Program k
  | bind (op : Op k) (rest : Program (k+1)) : Program k

def Program.code (base lim : Term k) : Program k→Plan k
  | .emit fields => NativeGraphFrame.header (fun i=>NativeGraphFrame.unary (by decide:8≤252) i (fields i)) 8 le_rfl
  | .bind op p => op.bind base lim (p.code base.up lim.up)

def Program.result (v : Fin k→Nat) : Program k → Fin 8→Nat
  | .emit fields => fun i=>(fields i).eval v
  | .bind op p => p.result (extend v (op.value v))

def Program.Fits (bound : Nat) (v : Fin k→Nat) : Program k → Prop
  | .emit fields => ∀ i,(fields i).eval v≤bound
  | .bind op p => op.room v<bound ∧ p.Fits bound (extend v (op.value v))

def headerBytes (v : Fin 8→Nat) := (RawFamily.header v 8 le_rfl).flatMap (NativeGraphFrame.bytes (by decide))

theorem emitted (p : Program k) (base lim : Term k) (v : Fin k→Nat) (m : Int→Bool) (C : Nat)
    (grid : Powers m (base.eval v) (lim.eval v) C) (fits : p.Fits (lim.eval v) v) :
    text_ (lim.eval v) m C (p.code base lim) v=headerBytes (p.result v) := by
  induction p with
  | emit fields =>
    exact NativeGraphFrame.header_ (by decide:8≤252) _ _ v m C (lim.eval v)
      (fun i=>NativeGraphFrame.unary_ (by decide) i (fields i) v m C _ (fits i)) 8 le_rfl
  | bind op p ih =>
    change text_ _ _ _ (op.bind base lim _) v=_
    rw [selectedOp op base lim _ v m C grid fits.1]
    have next := ih base.up lim.up (extend v (op.value v))
      (by simpa only [Term.lifted] using grid) (by simpa only [Term.lifted] using fits.2)
    simpa only [Term.lifted] using next

end Paper7.CP131.DiagonalPublicProgram
#print axioms Paper7.CP131.DiagonalPublicProgram.selectedOp
#print axioms Paper7.CP131.DiagonalPublicProgram.emitted
