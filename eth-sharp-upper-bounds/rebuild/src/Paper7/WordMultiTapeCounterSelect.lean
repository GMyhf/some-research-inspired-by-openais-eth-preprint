import Paper7.WordMultiTapePersistentBanks

/-! Finite dispatch on a small unary state head. All tests, decrements,
and the selected branch's own steps are charged. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt
open Call

def select (v : Fin k) : List (Stmt Z k)→Stmt Z k
  | []=>.skip
  | op::rest=>.cond v op (.seq (.dec v) (select v rest))

theorem selected (ops : List (Stmt Z k)) (i : Fin k) (s t : Store Z k) (j n : ℕ) (c : Stmt Z k)
    (found : ops[j]?=some c) (at_ : s.reg i=j) (ran : Does c (s.set i 0) n t) :
    Does (select i ops) s (2*j+1+n) t := by
  induction ops generalizing s j with
  | nil=>simp at found
  | cons op ops ih=>
    cases j with
    | zero=>
      have h : op=c:=Option.some.inj found;subst op
      have same : s.set i 0=s:=at_ ▸ set_self s i
      rw [same] at ran
      exact Does.yes at_ ran
    | succ j=>
      let T:=s.set i j
      have dec_ : Does (.dec i) s 1 T:=by
        have h : Does (.dec i) s 1 (s.set i (s.reg i-1)):=Does.dec ..
        rw [at_,Nat.add_sub_cancel] at h;exact h
      have inner:=ih T j found (set_reg ..) (by simpa only [T,set_twice] using ran)
      have actual:=Does.no (i:=i) (b:=.seq (.dec i) (select i ops)) (a:=op) (by rw [at_];omega) (Does.seq dec_ inner)
      simpa only [select,show 1+(1+(2*j+1+n))=2*(j+1)+1+n from by omega] using actual

namespace Call

theorem set_parent (p : Fin k→ℕ) (s : Store Z h) (i : Fin k) (v : ℕ) :
    (pack p s).set (parent h i) v=pack (update p i v) s := by
  let a:Store Z k:=⟨p,s.out⟩
  have old : pack p s=Placement.fill (parentBank k h) (saved (k:=k) s.reg) a:=represented_full a s.reg
  have updated : pack (update p i v) s=Placement.fill (parentBank k h) (saved (k:=k) s.reg) (a.set i v):=represented_full (a.set i v) s.reg
  rw [old,updated,Placement.fill_set]
  rfl

end Call
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.selected
