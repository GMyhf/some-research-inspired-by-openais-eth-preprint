import Paper7.WordMultiTapeTableauMotion

/-! Each emitted response bit comes from the machine's actual finite
table. The succeeding register, head and tape cells implement one
ordinary source transition, including stationary behavior after halt. -/
namespace Paper7.WordSimulation.MultiTape.UniformTableau
open CounterCode.Stmt.Emitter BooleanTree

def command (M : Machine q k B) (base W : Term d) (a : Answer q k B):=Formula.lookup (reading q k B base W) M a

theorem command_read (M : Machine q k B) (base W : Term d) (a : Answer q k B) (v : Fin d→ℕ) (m : ℤ→Bool) (o : ℤ) (C : Config q k B)
    (old : content (base.eval v) (W.eval v) m o C) (vis : Visible o (W.eval v) C) :
    (command M base W a).value v m=actionBits (result M (code (read C))) a:=by
  rw [command,Formula.lookup_eval]
  exact congrArg (fun p=>actionBits (result M (code p)) a) (funext (read_value q k B base W v m o C old vis))
theorem command_safe (M : Machine q k B) (base W : Term d) (a : Answer q k B) (v : Fin d→ℕ) :
    (command M base W a).safe v (base.eval v+count q k B (W.eval v)):=
  Formula.lookup_safe _ _ _ _ _ (read_safe q k B base W v)

def newReg (k B : ℕ) (base W : Term d) (i : Fin q) : Formula d:=
  .bit (actionTerm base W (.inl (.inl i) : Answer q k B))

def newLane (q : ℕ) (base W idx : Term d) : Lane k B→Formula d
  | .inl j=>arriving (q:=q) base W idx j B
  | .inr (j,h)=>Formula.choose (.bit (laneTerm q base W (.inl j : Lane k B) idx))
    (.bit (actionTerm base W (.inl (.inr (j,h)) : Answer q k B))) (.bit (laneTerm q base W (.inr (j,h)) idx))

theorem new_reg (base W : Term d) (v : Fin d→ℕ) (i : Fin q) (m : ℤ→Bool) (C : Config q k B) (a : Action q k B)
    (act : ∀z,m (actionLoc (base.eval v) (W.eval v) z)=actionBits a z) :
    (newReg k B base W i).value v m=(applyAction a C).register i:=by
  rw [newReg,bit_value,act_value];exact act _

theorem new_lane (base W idx : Term d) (v : Fin d→ℕ) (i : Fin (W.eval v)) (at_ : idx.eval v=i.val)
    (l : Lane k B) (m : ℤ→Bool) (o : ℤ) (C : Config q k B) (a : Action q k B)
    (old : content (base.eval v) (W.eval v) m o C)
    (act : ∀z,m (actionLoc (base.eval v) (W.eval v) z)=actionBits a z) (vis : Visible o (W.eval v) C) :
    (newLane q base W idx l).value v m=pin o (applyAction a C) (.inr (l,i)):=by
  rcases l with j|⟨j,h⟩
  · exact arrived q B base W idx v i at_ j m o C a old act vis
  · simp only [newLane,Formula.choose_value,bit_value,lane_value,act_value,at_,act]
    have head:=old (.inr (.inl j,i));have data:=old (.inr (.inr (j,h),i))
    change m (laneLoc q (base.eval v) (W.eval v) (.inl j : Lane k B) i.val)=decide (C.head j=position o i) at head
    change m (laneLoc q (base.eval v) (W.eval v) (.inr (j,h)) i.val)=C.tape j (position o i) h at data
    rw [head,data];simp [pin,applyAction,actionBits,eq_comm]

theorem new_reg_safe (k B : ℕ) (base W : Term d) (v : Fin d→ℕ) (i : Fin q) :
    (newReg k B base W i).safe v (base.eval v+stride q k B (W.eval v)):=by
  rw [newReg,bit_safe,act_value];apply act_lt

theorem new_lane_safe (q : ℕ) (base W idx : Term d) (v : Fin d→ℕ) (i : Fin (W.eval v)) (at_ : idx.eval v=i.val) (l : Lane k B) :
    (newLane q base W idx l).safe v (base.eval v+stride q k B (W.eval v)):=by
  rcases l with j|⟨j,h⟩
  · exact arriving_safe q B base W idx v j
  · have h1:=col_lt (base.eval v) (W.eval v) (q:=q) (.inr ((.inl j : Lane k B),i))
    have h2:=act_lt (base.eval v) (W.eval v) (.inl (.inr (j,h)) : Answer q k B)
    have h3:=col_lt (base.eval v) (W.eval v) (q:=q) (.inr (.inr (j,h),i))
    have le : base.eval v+count q k B (W.eval v)≤base.eval v+stride q k B (W.eval v):=by dsimp [stride];omega
    simpa only [newLane,Formula.choose,bin_safe,bit_safe,lane_value,act_value,at_,lane_loc] using
      And.intro (And.intro (h1.trans_le le) h2) (And.intro (h1.trans_le le) (h3.trans_le le))

end Paper7.WordSimulation.MultiTape.UniformTableau
#print axioms Paper7.WordSimulation.MultiTape.UniformTableau.new_lane
