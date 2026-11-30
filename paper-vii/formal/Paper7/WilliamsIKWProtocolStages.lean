import Paper7.WilliamsIKWProtocolObstruction

/-! The carrying check along a challenge string equals a conjunction of
local adjacent-row equations. A polynomial ordinary verifier can recompute
each pair from the same fixed proof and then test all rows, including the
initial zero and the unique terminal substitution. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck.Stages
def points {Q:ℕ} (xs:List (Fin Q)) := xs.map (fun z=>(z.val:ℤ))
def before (pre all_:List ℤ) (i:ℕ) := pre++all_.take i
def left (a:Strategy) (pre all_:List ℤ) (c:ℤ) : ℕ→ℤ
  | 0 => c
  | i+1 => (a (all_.length-(i+1)) (before pre all_ i)).eval (all_[i]?.getD 0)
def right (e:Expr) (a:Strategy) (pre all_:List ℤ) (i:ℕ) : ℤ :=
  if i<all_.length then
    let q:=a (all_.length-(i+1)) (before pre all_ i)
    q.eval 0+q.eval 1
  else e.at_ (pre++all_)
theorem extended (pre:List ℤ) (z:ℤ) (xs:List ℤ) (i:ℕ) :
    before pre (z::xs) (i+1)=before (pre++[z]) xs i := by
  simp only [before,List.take_succ_cons,List.append_assoc,List.singleton_append]
theorem left_succ (a:Strategy) (pre:List ℤ) (c z:ℤ) (xs:List ℤ) (i:ℕ):
    left a pre (z::xs) c (i+1)=left a (pre++[z]) xs ((a xs.length pre).eval z) i := by
  cases i with
  | zero=>simp [left,before]
  | succ i=>rw [left,left,extended];simp only [List.length_cons,Nat.add_sub_add_right,List.getElem?_cons_succ]
theorem right_succ (e:Expr) (a:Strategy) (pre:List ℤ) (z:ℤ) (xs:List ℤ) (i:ℕ):
    right e a pre (z::xs) (i+1)=right e a (pre++[z]) xs i := by
  simp only [right,List.length_cons,Nat.add_lt_add_iff_right,Nat.add_sub_add_right,extended,List.append_assoc,List.singleton_append]
theorem local_checks {Q:ℕ} (e:Expr) (a:Strategy) (pre:List ℤ) (c:ℤ) (zs:List (Fin Q)) :
    check e a pre c zs ↔ ∀i:Fin (zs.length+1),left a pre (points zs) c i.val=right e a pre (points zs) i.val := by
  induction zs generalizing pre c with
  | nil => simp [check,points,left,right]
  | cons z zs ih =>
    rw [check,ih]
    constructor
    · rintro ⟨first,rest⟩ i
      refine Fin.cases ?_ (fun j=>?_) i
      · simpa [left,right,before,points] using first
      · simpa only [points,List.map_cons,Fin.val_succ,left_succ,right_succ,List.length_map] using rest j
    · intro all_
      refine ⟨?_,fun j=>?_⟩
      · simpa [left,right,before,points] using all_ 0
      · simpa only [points,List.map_cons,Fin.val_succ,left_succ,right_succ,List.length_map] using all_ j.succ

theorem faithful {Q R:ℕ} (e:Expr) (a:Strategy) (allowed:ℤ→Prop)
    (agree:∀k pre,pre.length+1+k=R→(∀u∈pre,allowed u)→a k pre=honest e k pre)
    (legit:∀z:Fin Q,allowed (z.val:ℤ)) (pre:List ℤ) (zs:List (Fin Q))
    (fits:pre.length+zs.length=R) (seen:∀u∈pre,allowed u) :
    check e a pre (total e pre zs.length) zs := by
  induction zs generalizing pre with
  | nil=>simp [check,total,cube,atBits]
  | cons z zs ih=>
    have match_ := agree zs.length pre (by simp only [List.length_cons] at fits;omega) seen
    rw [check,match_]
    refine ⟨cut ..,?_⟩
    rw [honest_eval]
    apply ih
    · simp only [List.length_append,List.length_cons,List.length_nil] at fits ⊢;omega
    · intro u hu;rcases List.mem_append.mp hu with old|last
      · exact seen u old
      · rw [List.mem_singleton.mp last];exact legit z
end Paper7.WilliamsIKW.SumCheck.Stages
#print axioms Paper7.WilliamsIKW.SumCheck.Stages.local_checks
#print axioms Paper7.WilliamsIKW.SumCheck.Stages.faithful
