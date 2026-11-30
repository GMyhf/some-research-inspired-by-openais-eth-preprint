import TinySign

/-! Print the canonical standard p-bit residue of 2^u, with u a
bounded measured integer. No unary spelling of the exponential integer:
exactly p bit positions are visited, and bit u is set only if u<p. -/
noncomputable section
namespace SharpETH.Compact.PowerWord
open Paper7
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Parts
open NativeDfsNetwork.Directory.Creation.Assemble NativePhysicalSlots.Stream
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionCoordinateInput

def dim (p ell u : ℕ) : Fin 3→ℕ := ![p,ell,u]
def bound : Term 3 :=
  (((Term.var 1).plus (.constant 1)).times ((Term.var 0).plus (.constant 1))).plus
    ((Term.var 2).plus (.constant 1))
def code : Plan 3 :=
  .guard_ (.not (.pure_ (.eq (.var 1) (.constant 0))))
    (.seq (times (.var 0) (put (.pure_ (.eq index (Term.var (k:=3) 2).up))))
      (many (((Term.var 1).minus (.constant 1)).times (.var 0)) false))

theorem scalar_bits (p u : ℕ) :
    NativeBinary.encode p ((2:Coeff p)^u) =
      List.ofFn (fun i : Fin p => decide (i.val=u)) := by
  rw [← show ((2^u:ℕ):Coeff p) = (2:Coeff p)^u by simp,
    NativeBinary.encode_cast,NativeBinary.low_digits]
  apply congrArg List.ofFn
  funext i
  rw [Nat.testBit_two_pow]
  by_cases h : u=i.val <;> simp [h,eq_comm]

def answer (p ell u : ℕ) :=
  words p ell (finiteReads p ell (TinySign.scalar p ell ((2:Coeff p)^u)))

theorem bound_val (p ell u : ℕ) : bound.eval (dim p ell u) = (ell+1)*(p+1)+(u+1) := by
  unfold bound
  change ((((Term.var (k:=3) 1).plus (.constant 1)).times
    ((Term.var 0).plus (.constant 1))).eval (dim p ell u)) +
      ((Term.var (k:=3) 2).plus (.constant 1)).eval (dim p ell u) = _
  rw [Term.times_value]
  rfl

theorem written (p ell u : ℕ) :
    text_ (bound.eval (dim p ell u)) (memory []) 0 code (dim p ell u) = answer p ell u := by
  classical
  let v := dim p ell u
  let U := bound.eval v
  have shape : U=(ell+1)*(p+1)+(u+1) := bound_val p ell u
  have covers : ell*p≤U := by
    rw [shape]
    have seen : ell*p ≤ (ell+1)*(p+1) := Nat.mul_le_mul (Nat.le_succ ell) (Nat.le_succ p)
    exact seen.trans (Nat.le_add_right ..)
  have pU : p≤U := by
    rw [shape]
    have seen : 1*p ≤ (ell+1)*(p+1) :=
      Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le ell)) (Nat.le_succ p)
    rw [Nat.one_mul] at seen
    exact seen.trans (Nat.le_add_right ..)
  have tail : ((ell-1)*p)≤U :=
    (Nat.mul_le_mul_right p (Nat.sub_le ell 1)).trans covers
  unfold answer
  rw [TinySign.scalar_words,scalar_bits]
  by_cases h : ell=0
  · have no : ¬(Rel.not (.pure_ (.eq (.var 1) (.constant 0)))).holds v (memory []) 0 := by
      change ¬ (¬ell=0)
      exact not_not_intro h
    unfold code
    rw [text_,if_neg no,if_pos h]
  · have yes : (Rel.not (.pure_ (.eq (.var 1) (.constant 0)))).holds v (memory []) 0 := h
    unfold code
    rw [text_,if_pos yes,if_neg h,text_]
    rw [many_ _ _ _ _ _ _
      (by rw [Term.times_value]; exact tail)]
    rw [repeat_ _ _ _ _ _ _ (show (Term.var (k:=3) 0).eval v≤U from pU)]
    have eqP : (Term.var (k:=3) 0).eval v=p := rfl
    have eqTail : (((Term.var (k:=3) 1).minus (.constant 1)).times (.var 0)).eval (dim p ell u)=(ell-1)*p := by
      rw [Term.times_value];rfl
    rw [eqP,eqTail]
    change ((List.range p).flatMap (fun i => text_ U (memory []) 0
      (put (.pure_ (.eq index (Term.var (k:=3) 2).up))) (extend v i))) ++
      List.replicate ((ell-1)*p) false = _
    congr 1
    rw [← flatten_range p (fun i => decide (i=u))]
    apply List.flatMap_congr
    intro i _
    rw [one_]
    apply congrArg (fun b => [b])
    apply determined
    rw [decide_eq_true_eq]
    change (index.eval (extend v i)=(Term.var (k:=3) 2).up.eval (extend v i)) ↔ i=u
    rw [index_value,Term.lifted]
    rfl

theorem produced {α : Type} (src : α→Files.Word) (p ell u : α→ℕ)
    (P : Prints src (fun a=>tally (p a))) (L : Prints src (fun a=>tally (ell a)))
    (U : Prints src (fun a=>tally (u a))) :
    Prints src (fun a=>answer (p a) (ell a) (u a)) := by
  let ds := fun a : α => dim (p a) (ell a) (u a)
  have fields (i : Fin 3) : Prints src (fun a=>tally (ds a i)) := by
    fin_cases i
    · exact P
    · exact L
    · exact U
  have req := frame src (by decide : 3≤252) ds (fun _=>[]) fields (constant src [])
  obtain ⟨D,o,F,A,e,clk,result⟩ := physical (by decide:3≤252) (.empty:Family 3) code bound (.constant 0)
  refine req.raw (q:=fun a=>RawFamily.binarySource (by decide:3≤252) (ds a) []) clk ?_
  intro a
  have h : 0<bound.eval (ds a) := by
    change 0<bound.eval (dim (p a) (ell a) (u a))
    rw [bound_val]; omega
  have run := result (ds a) [] h
  exact run.trans (written (p a) (ell a) (u a))

#print axioms scalar_bits
#print axioms written
#print axioms produced
end SharpETH.Compact.PowerWord