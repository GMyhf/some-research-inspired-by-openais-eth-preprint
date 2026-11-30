import Paper7.WordMultiTapeTableauLayout
import Paper7.WordMultiTapeFormulaConnectives

/-! Concrete formulas use the same row coordinates as the typed
reference configurations, including all tape positions and directions. -/
namespace Paper7.WordSimulation.MultiTape.UniformTableau
open CounterCode.Stmt.Emitter BooleanTree

def loc (base W : ℕ) (c : Col q k B W):=base+(colCode q k B W c).val
def laneLoc (q base W : ℕ) (l : Lane k B) (i : ℕ):=base+(q+(i+W*(laneCode k B l).val))
def actionLoc (base W : ℕ) (a : Answer q k B):=base+(count q k B W+(answerCode q k B a).val)

theorem reg_loc (b : ℕ) (i : Fin q) : loc (k:=k) (B:=B) b W (.inl i)=b+i.val:=rfl
theorem lane_loc (b : ℕ) (l : Lane k B) (i : Fin W) : loc b W (q:=q) (.inr (l,i))=laneLoc q b W l i.val:=rfl

theorem reg_value (b : Term d) (v : Fin d→ℕ) (i : Fin q): (regTerm b i).eval v=b.eval v+i.val:=rfl
theorem lane_value (b W : Term d) (v : Fin d→ℕ) (l : Lane k B) (i : Term d):
    (laneTerm q b W l i).eval v=laneLoc q (b.eval v) (W.eval v) l (i.eval v):=by
  simp only [laneTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,laneLoc]
theorem act_value (b W : Term d) (v : Fin d→ℕ) (a : Answer q k B):
    (actionTerm b W a).eval v=actionLoc (b.eval v) (W.eval v) a:=by
  simp only [actionTerm,Term.plus,Term.eval,Bin.eval,cell_count,actionLoc]

theorem addr_col (n t : ℕ) (c : Col q k B W) :
    address n t (.inl c)=loc (rowBase n t q k B W) W c:=rfl
theorem addr_action (n t : ℕ) (a : Answer q k B) :
    address n t (W:=W) (.inr a)=actionLoc (rowBase n t q k B W) W a:=rfl
theorem col_lt (b W : ℕ) (c : Col q k B W) : loc b W c<b+count q k B W:=Nat.add_lt_add_left (colCode q k B W c).isLt b
theorem act_lt (b W : ℕ) (a : Answer q k B) : actionLoc b W a<b+stride q k B W:=by
  have:= (answerCode q k B a).isLt;dsimp [actionLoc,stride];omega
theorem col_model (M : Machine q k B) (C : Config q k B) (o : ℤ) (x : Fin n→Bool) (W t : ℕ) (c : Col q k B W) :
    model M C o x W (loc (rowBase n t q k B W) W c)=pin o (MultiTape.run M C t) c:=
  indexed M C o x W (.inr (t,.inl c))
theorem act_model (M : Machine q k B) (C : Config q k B) (o : ℤ) (x : Fin n→Bool) (W t : ℕ) (a : Answer q k B) :
    model M C o x W (actionLoc (rowBase n t q k B W) W a)=actionBits (result M (code (read (MultiTape.run M C t)))) a:=
  indexed M C o x W (.inr (t,.inr a))

def content (base W : ℕ) (m : ℤ→Bool) (o : ℤ) (C : Config q k B):=
  ∀c : Col q k B W,m (loc base W c)=pin o C c

def reading (q k B : ℕ) (base W : Term d) : Query q k B→Formula d
  | .inl i=>.bit (regTerm base i)
  | .inr (j,h)=>.any W (let i:=Term.var (Fin.last d)
      Formula.binary (· && ·) (.bit (laneTerm q base.up W.up (.inl j : Lane k B) i))
        (.bit (laneTerm q base.up W.up (.inr (j,h)) i)))

theorem bit_value (e : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) : (Formula.bit e).value v m=m (e.eval v):=rfl
theorem bit_safe (e : Term d) (v : Fin d→ℕ) (t : ℕ) : (Formula.bit e).safe v t ↔ e.eval v<t:=Iff.rfl
theorem bin_safe (f : Bool→Bool→Bool) (a b : Formula d) (v : Fin d→ℕ) (t : ℕ) :
    (Formula.binary f a b).safe v t ↔ a.safe v t ∧ b.safe v t:=Iff.rfl

theorem read_value (q k B : ℕ) (base W : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (o : ℤ) (C : Config q k B)
    (old : content (base.eval v) (W.eval v) m o C) (vis : Visible o (W.eval v) C) (p : Query q k B) :
    (reading q k B base W p).value v m=read C p:=by
  rcases p with i|⟨j,h⟩
  · exact old (.inl i)
  · apply Bool.eq_iff_iff.mpr
    simp only [reading,Formula.any_value,List.any_eq_true,List.mem_range,Formula.binary_value,bit_value,
      lane_value,Term.lifted,Term.eval,extend,Fin.lastCases_last,Bool.and_eq_true]
    constructor
    · rintro ⟨i,hi,at_,bit⟩
      let ix : Fin (W.eval v):=⟨i,hi⟩
      have hp:=old (.inr (.inl j,ix));have dp:=old (.inr (.inr (j,h),ix))
      change m (laneLoc q (base.eval v) (W.eval v) (.inl j : Lane k B) i)=decide (C.head j=position o ix) at hp
      change m (laneLoc q (base.eval v) (W.eval v) (.inr (j,h)) i)=C.tape j (position o ix) h at dp
      rw [hp,decide_eq_true_eq] at at_
      change C.tape j (C.head j) h=true;rw [at_,←dp];exact bit
    · intro bit
      obtain ⟨i,hi⟩:=vis j
      have hp:=old (.inr (.inl j,i));have dp:=old (.inr (.inr (j,h),i))
      refine ⟨i.val,i.isLt,?_,?_⟩
      · exact hp.trans (by change decide (C.head j=position o i)=true;exact decide_eq_true hi)
      · exact dp.trans (by change C.tape j (position o i) h=true;rw [←hi];exact bit)

theorem read_safe (q k B : ℕ) (base W : Term d) (v : Fin d→ℕ) (p : Query q k B) :
    (reading q k B base W p).safe v (base.eval v+count q k B (W.eval v)):=by
  rcases p with i|⟨j,h⟩
  · exact col_lt _ _ (.inl i)
  · apply (Formula.any_safe ..).2;intro i hi
    let ix : Fin (W.eval v):=⟨i,hi⟩
    have head:=col_lt (base.eval v) (W.eval v) (q:=q) (.inr ((.inl j : Lane k B),ix))
    have data:=col_lt (base.eval v) (W.eval v) (q:=q) (.inr (.inr (j,h),ix))
    simpa only [bin_safe,bit_safe,lane_value,Term.lifted,Term.eval,
      extend,Fin.lastCases_last,lane_loc] using And.intro head data

end Paper7.WordSimulation.MultiTape.UniformTableau
#print axioms Paper7.WordSimulation.MultiTape.UniformTableau.read_value
