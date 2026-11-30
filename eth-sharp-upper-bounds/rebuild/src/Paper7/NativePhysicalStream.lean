import Paper7.PermissionBarePhysicalArithmetic

/-! A source file is emitted by a fixed nested loop with guarded
Boolean bits. Every loop bound and test is a physical program term.
The evaluation below retains an explicit slot for each candidate.
The ordinary output machine subsequently discards inactive slots. -/
namespace Paper7.NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionBarePhysicalField

inductive Plan:ℕ→Type where
  | bit (enable value:Rel k):Plan k
  | seq (first last:Plan k):Plan k
  | guard_ (condition:Rel k) (body:Plan k):Plan k
  | loop (body:Plan (k+1)):Plan k

def width (U:Term d):{k:ℕ}→Plan k→Term d
  | _,.bit ..=>.constant 1
  | _,.seq p q=>(width U p).plus (width U q)
  | _,.guard_ _ p=>width U p
  | _,.loop p=>U.times (width U p)

def cells (U:ℕ):{k:ℕ}→Plan k→ℕ
  | _,.bit ..=>1 | _,.seq p q=>cells U p+cells U q | _,.guard_ _ p=>cells U p | _,.loop p=>U*cells U p

theorem width_ (p:Plan k) (U:Term d) (v:Fin d→ℕ):(width U p).eval v=cells (U.eval v) p:=by
  induction p with
  | bit=>rfl
  | seq p q l r=>change (width U p).eval v+(width U q).eval v=_;rw [l,r];rfl
  | guard_ _ _ ih=>exact ih
  | loop p ih=>rw [width,Term.times_value,ih];rfl

theorem positive (p:Plan k) {U:ℕ} (yes:0<U):0<cells U p:=by
  induction p with
  | bit=>exact Nat.zero_lt_one
  | seq p q l r=>exact add_pos l r
  | guard_ _ _ ih=>exact ih
  | loop p ih=>exact Nat.mul_pos yes ih

def output (mode:Bool) (U:ℕ) (m:ℤ→Bool) (cap:ℕ):{k:ℕ}→Plan k→(Fin k→ℕ)→ℕ→Prop
  | _,.bit en dat,v,j=>j=0 ∧ (if mode then dat else en).holds v m cap
  | _,.seq p q,v,j=>if j<cells U p then output mode U m cap p v j else output mode U m cap q v (j-cells U p)
  | _,.guard_ c p,v,j=>c.holds v m cap ∧ output mode U m cap p v j
  | _,.loop p,v,j=>j/(cells U p)<U ∧ output mode U m cap p (extend v (j/cells U p)) (j%cells U p)

def probe (mode:Bool):{k d:ℕ}→Plan k→(Fin k→Term d)→Term d→Term d→Rel d
  | _,_,.bit en dat,env,_,j=>.and (.pure_ (.eq j (.constant 0))) ((if mode then dat else en).pull env)
  | _,_,.seq p q,env,U,j=>let w:=width U p;let lo:=Rel.pure_ (less j w)
    .or (.and lo (probe mode p env U j)) (.and (.not lo) (probe mode q env U (j.minus w)))
  | _,_,.guard_ h p,env,U,j=>.and (h.pull env) (probe mode p env U j)
  | _,_,.loop p,env,U,j=>let w:=width U.up p;let start:=index.times w;let off:=j.up.minus start
    .ex U (.and (.pure_ (.neg (less j.up start))) (.and (.pure_ (less off w))
      (probe mode p (Family.Window.raise env) U.up off)))

theorem addresses (mode:Bool) (p:Plan k) (env:Fin k→Term d) (U j:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ) (pos:0<U.eval v):
    (probe mode p env U j).holds v m cap ↔ output mode (U.eval v) m cap p (Family.Window.args env v) (j.eval v):=by
  induction p generalizing d with
  | bit a b=>exact and_congr Iff.rfl (Rel.pulled ..)
  | guard_ c p ih=>exact and_congr (Rel.pulled ..) (ih env U j v pos)
  | seq p q lp rp=>
    let w:=width U p;let X:=j.eval v;let W:=cells (U.eval v) p
    have low:(less j w).holds v↔X<W:=(less_ j w v).trans (by rw [show w.eval v=W from width_ ..])
    have r:=rp env U (j.minus w) v pos
    change _↔output mode (U.eval v) m cap q (Family.Window.args env v) (X-w.eval v) at r
    rw [show w.eval v=W from width_ ..] at r
    change (((less j w).holds v∧_)∨(¬(less j w).holds v∧_))↔(if X<W then _ else _)
    rw [low,lp env U j v pos,r]
    by_cases small:X<W
    · simp only [small,if_true,true_and,not_true_eq_false,false_and,or_false]
    · simp only [small,if_false,false_and,not_false_eq_true,true_and,false_or]
      rfl
  | loop p ih=>
    let X:=j.eval v;let N:=U.eval v;let W:=cells N p;let E:=Family.Window.args env v
    have nonzero:0<W:=positive p pos
    have body (t:ℕ):
      let z:=extend v t;let w:=width U.up p;let start:=index.times w;let off:=j.up.minus start
      ((.and (.pure_ (.neg (less j.up start))) (.and (.pure_ (less off w)) (probe mode p (Family.Window.raise env) U.up off))):Rel (d+1)).holds z m cap ↔
        t*W≤X ∧ X-t*W<W ∧ output mode N m cap p (extend E t) (X-t*W):=by
      dsimp only
      let z:=extend v t;let w:=width U.up p;let start:=index.times w;let off:=j.up.minus start
      have U':U.up.eval z=N:=Term.lifted ..
      have wt:w.eval z=W:=(width_ ..).trans (congrArg (fun n=>cells n p) U')
      have st:start.eval z=t*W:=by rw [Term.times_value,index_value,wt]
      have off_:off.eval z=X-t*W:=by change j.up.eval z-start.eval z=_;rw [Term.lifted,st]
      have tail_:=ih (Family.Window.raise env) U.up off z (U' ▸ pos)
      rw [U',Family.Window.raise_value,off_] at tail_
      change (¬(less j.up start).holds z∧(less off w).holds z∧_)↔_
      rw [less_,less_,tail_,Term.lifted,st,wt,off_];exact and_congr (not_lt) Iff.rfl
    change (∃t<N,_)↔X/W<N∧_
    constructor
    · rintro ⟨t,ht,hit⟩;obtain ⟨lo,hi,out⟩:=(body t).mp hit
      have divide:X/W=t:=Nat.div_eq_of_lt_le lo (by rw [Nat.succ_mul];omega)
      have spare:X%W=X-t*W:=by have h:=Nat.div_add_mod' X W;rw [divide] at h;omega
      rw [divide,spare];exact ⟨ht,out⟩
    · rintro ⟨hit,out⟩
      have h:=Nat.div_add_mod X W
      have st:X/W*W≤X:=by rw [Nat.mul_comm];omega
      have rem:X-X/W*W=X%W:=by rw [Nat.mul_comm (X/W) W];omega
      refine ⟨X/W,hit,(body _).mpr ⟨st,?_,?_⟩⟩
      · rw [rem];exact Nat.mod_lt _ nonzero
      · rwa [rem]

end Paper7.NativePhysicalSlots.Stream
#print axioms Paper7.NativePhysicalSlots.Stream.addresses
