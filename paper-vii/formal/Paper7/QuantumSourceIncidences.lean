import Paper7.QuantumGateDimensions
import Paper7.QuantumChronologicalTensors

/-! A single chronological scan of the original bytes marks exactly the
two named endpoints of every two-wire instruction. The bank is indexed
by date, side, and physical wire name. Every unmarked entry remains zero. -/
namespace Paper7.QuantumIncidenceBank
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumGateBytes QuantumGateWalk NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages.Preparation ResidueVerdict
def cell (L t side i:ℕ):=L+(2*t+side)*(L+1)+i
def addr (L t:Term k) (side:Bool) (i:Term k):Term k:=
  (L.plus ((((Term.constant 2).times t).plus (.constant side.toNat)).times (L.plus (.constant 1)))).plus i
def leftA:Term 7:=addr (.var 0) (.var 3) false (.var 5)
def rightA:Term 7:=addr (.var 0) (.var 3) true (.var 6)
def program:Family 7:=.branch ((Term.var 4).minus (.constant 6)) (.constant 0) .empty
  (.seq (put leftA true) (put rightA true))
def touched (g:Gate n) (s:Bool) (i:ℕ):Bool:=match g with
  | .single ..=>false | .double a b _ _=>decide (i=if s then b.val else a.val)
theorem distinct_ (L t r i u v j:ℕ) (hr:r<2) (hv:v<2) (hi:i<L+1) (hj:j<L+1):
    cell L t r i=cell L u v j↔t=u ∧ r=v ∧ i=j:=by
  constructor
  · intro eq
    have h:(2*t+r)*(L+1)+i=(2*u+v)*(L+1)+j:=by unfold cell at eq;omega
    have mi:=congrArg (·%(L+1)) h
    simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at mi
    have mv:(2*t+r)*(L+1)=(2*u+v)*(L+1):=by omega
    have both:=Nat.eq_of_mul_eq_mul_right (by omega:0<L+1) mv
    omega
  · rintro ⟨rfl,rfl,rfl⟩;rfl
theorem position_ (D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (a:ℕ):
    rows 0 m ((put D true).rows v) a=if a=D.eval v then true else m a:=by
  change writeRow 0 m (gate _ _ _ _) a=_;rw [gate_value];by_cases eq:a=D.eval v
  · subst a;simp
  · rw [if_neg eq,if_neg (by omega)]
theorem tick (g:Gate n) (L B j a:ℕ) (m:ℤ→Bool):
    rows 0 m (program.rows (regs (parameters L n B) j g)) a=
      match g with
      | .single ..=>m a
      | .double x y _ _=>if a=cell L j 1 y.val ∨ a=cell L j 0 x.val then true else m a:=by
  have gates (c:Double) : ¬doubleTag c-6=0:=by cases c <;>decide
  have solo (c:Single) : singleTag c-6=0:=by cases c <;>decide
  cases g with
  | single i g=>
    change rows 0 m (if singleTag g-6=0 then [] else _) a=m a
    rw [if_pos (solo g)];rfl
  | double x y h g=>
    change rows 0 m (if doubleTag g-6=0 then [] else _) a=_
    rw [if_neg (gates g)];simp only [Family.rows,rows_append];rw [position_,position_]
    have la:leftA.eval (regs (parameters L n B) j (.double x y h g))=cell L j 0 x.val:=by
      simp only [leftA,addr,Term.plus,Term.times_value,Term.eval,Bin.eval];rfl
    have ra:rightA.eval (regs (parameters L n B) j (.double x y h g))=cell L j 1 y.val:=by
      simp only [rightA,addr,Term.plus,Term.times_value,Term.eval,Bin.eval];rfl
    rw [la,ra];change (if a=cell L j 1 y.val then true else if a=cell L j 0 x.val then true else m a)=_
    by_cases right_:a=cell L j 1 y.val <;>simp [right_]
theorem source (L n B j:ℕ) (g:Gate n) (m:ℤ→Bool):agree L (rows 0 m (program.rows (regs (parameters L n B) j g))) m:=by
  intro a ha;rw [tick];cases g with
  | single=>rfl
  | double x y _ _=>simp only [cell,if_neg (show ¬(a=L+(2*j+1)*(L+1)+y.val ∨ a=L+(2*j+0)*(L+1)+x.val) by omega)]
def mark (gs:List (Gate n)) (t:ℕ) (s:Bool) (i:ℕ):Bool:=if h:t<gs.length then touched gs[t] s i else false
theorem collected (gs:List (Gate n)) (x z:Basis n) (t:ℕ) (s:Bool) (i:Fin n):
    let bs:=write gs x z;let L:=bs.length;let v:=parameters L n n.size
    rows 0 (memory bs) ((List.range gs.length).flatMap (ideal program gs v)) (cell L t s.toNat i.val)=mark gs t s i.val:=by
  let bs:=write gs x z;let L:=bs.length;let v:=parameters L n n.size
  have nL:n≤L:=by change n≤(write gs x z).length;rw [length_];omega
  have small (a:Fin n):a.val<L+1:=by have h:=a.isLt;omega
  have sd:s.toNat<2:=by cases s <;>decide
  have step (g:Gate n) (k:ℕ) (m:ℤ→Bool):
      rows 0 m (program.rows (regs v k g)) (cell L t s.toNat i.val)=
        if t=k ∧ touched g s i.val then true else m (cell L t s.toNat i.val):=by
    rw [tick];cases g with
    | single=>simp [touched]
    | double a b h g=>
      change (if cell L t s.toNat i.val=cell L k 1 b.val ∨ cell L t s.toNat i.val=cell L k 0 a.val then true else _)=_
      simp only [distinct_ L t _ _ k 1 _ sd (by decide) (small i) (small b),distinct_ L t _ _ k 0 _ sd (by decide) (small i) (small a)]
      cases s <;>simp [touched]
  have prefix_ (k:ℕ) (bound:k≤gs.length):
      rows 0 (memory bs) ((List.range k).flatMap (ideal program gs v)) (cell L t s.toNat i.val)=
        if t<k then mark gs t s i.val else false:=by
    induction k with
    | zero=>
      change memory bs (cell L t s.toNat i.val)=false
      exact memory_blank bs _ (Or.inr (by unfold cell;change (bs.length:ℤ)≤↑(bs.length+_+_);omega))
    | succ k ih=>
      have ok:k<gs.length:=by omega
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append,show ideal program gs v k=program.rows (regs v k gs[k]) from dif_pos ok,step,ih (by omega)]
      by_cases eq:t=k
      · subst t;simp [mark,ok]
      · simp [eq,show (t<k+1)↔t<k by omega]
  dsimp only;rw [prefix_ gs.length le_rfl];by_cases h:t<gs.length <;>simp [mark,h]
#print axioms collected
end Paper7.QuantumIncidenceBank
