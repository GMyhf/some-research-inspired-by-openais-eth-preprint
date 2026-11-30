import Paper7.MainUniformScopeCellFile
import Paper7.MainUniformWordFold
import Paper7.FinitePrecisionPhysicalWords

/-! Uniform addressing of all exchange neighbors. A changed digit is
decoded from the two independently numbered label words at the chosen
site. The machine re-encodes the updated two words in radix r. -/
noncomputable section
namespace Paper7.MainUniform.Walk
open Scope NativeDfsControl NativeDfsControl.Files Numbers Labels MainLayout
open scoped BigOperators

abbrev L (s:Scope.Source):=Label (Fin s.Q) (Fin s.r)
def left (c:Scope.Source) (u:L c):Fin c.words:=finFunctionFinEquiv (fun i=>(u i).1)
def right (c:Scope.Source) (u:L c):Fin c.words:=finFunctionFinEquiv (fun i=>(u i).2)
theorem code_pair (c:Scope.Source) (u:L c):c.code u=finProdFinEquiv (left c u,right c u):=rfl
theorem left_digit (c:Scope.Source) (u:L c) (j:Fin c.Q):c.digit (left c u) j=(u j).1:=
  congrFun (finFunctionFinEquiv.symm_apply_apply (fun i=>(u i).1)) j
theorem right_digit (c:Scope.Source) (u:L c) (j:Fin c.Q):c.digit (right c u) j=(u j).2:=
  congrFun (finFunctionFinEquiv.symm_apply_apply (fun i=>(u i).2)) j

variable {α:Type} (s:α→Word) (C:α→Scope.Input) (raw:Computes s (fun x=>(C x).file))
include raw

theorem words_ (u:(x:α)→L (C x).toSource) (code_:N s (fun x=>((C x).code (u x)).val)):
    N s (fun x=>(left (C x).toSource (u x)).val) ∧ N s (fun x=>(right (C x).toSource (u x)).val):=by
  let w:=fun x=>(C x).words
  have field:=Scope.Input.words_ s C raw
  let n:=fun x=>((C x).code (u x)).val
  let pos:=fun x=>(C x).db.positive
  have out:=split_file s w w n pos pos field field code_
  have equal (x:α):split (w x) (w x) (pos x) (pos x) (n x)=(left (C x).toSource (u x),right (C x).toSource (u x)):=split_rank _ _ _ _
  exact ⟨out.1.congr (fun x=>congrArg (fun p=>tally p.1.val) (equal x)),out.2.congr (fun x=>congrArg (fun p=>tally p.2.val) (equal x))⟩

theorem radix (j:(x:α)→Fin (C x).Q) (time:N s (fun x=>(j x).val)):N s (fun x=>(C x).r^(j x).val):=by
  have r:=Scope.Input.arg s C raw 4
  have prod:=PublicPower.from_ s (fun x=>(C x).r) (fun x=>(j x).val+1) (fun x=>(C x).I)
    (fun x=>(C x).groups) (fun x=>Nat.succ_pos _) (fun x=>(Nat.pow_le_pow_right (C x).toSource.groups (j x).isLt).trans (C x).room)
    r (plus time (const s 1)) (Scope.Input.arg s C raw 2)
  exact (quot prod r (fun x=>(C x).groups)).congr (fun x=>by
    dsimp only;change tally (((C x).r^((j x).val+1))/(C x).r)=_
    rw [pow_succ,Nat.mul_div_cancel _ (C x).groups])

theorem assemble (u:(x:α)→Fin (C x).Q→Fin (C x).r)
    (digit_:N (fun z:Σx,Fin (C x).Q=>pair (s z.1) (tally z.2.val)) (fun z=>(u z.1 z.2).val)):
    N s (fun x=>(finFunctionFinEquiv (u x)).val):=by
  let q:=fun z:Σx,Fin (C x).Q=>pair (s z.1) (tally z.2.val)
  have old:Computes q (s∘Sigma.fst):=(copy q).computes.first
  have power:=radix q (C∘Sigma.fst) (old.then_ (raw.reindex Sigma.fst)) Sigma.snd (copy q).computes.second
  let f:=fun x (j:Fin (C x).Q)=>(u x j).val*(C x).r^j.val
  have total:=sumFin s _ f (fun x=>(C x).nodes) (Scope.Input.arg s C raw 3) (mul digit_ power)
  exact total.congr (fun x=>congrArg tally (finFunctionFinEquiv_apply (u x)).symm)

theorem swapped (u:(x:α)→L (C x).toSource) (code_:N s (fun x=>((C x).code (u x)).val)):
    N s (fun x=>((C x).code (full (u x))).val):=by
  obtain ⟨l,r⟩:=words_ s C raw u code_
  exact plus l (mul (Scope.Input.words_ s C raw) r)

theorem neighbor (u:(x:α)→L (C x).toSource) (t:(x:α)→Fin (C x).Q) (code_:N s (fun x=>((C x).code (u x)).val))
    (selected:N s (fun x=>(t x).val)):N s (fun x=>((C x).code (exchange (t x) (u x))).val):=by
  let q:=fun z:Σx,Fin (C x).Q=>pair (s z.1) (tally z.2.val)
  have old:Computes q (s∘Sigma.fst):=(copy q).computes.first
  have data_:=old.then_ (raw.reindex Sigma.fst)
  have index:N q (fun z=>z.2.val):=(copy q).computes.second
  obtain ⟨l,r⟩:=words_ s C raw u code_
  have dl:=Scope.Input.digit_ q (C∘Sigma.fst) data_ Sigma.snd (fun z=>left (C z.1).toSource (u z.1)) index (old.then_ (l.reindex Sigma.fst))
  have dr:=Scope.Input.digit_ q (C∘Sigma.fst) data_ Sigma.snd (fun z=>right (C z.1).toSource (u z.1)) index (old.then_ (r.reindex Sigma.fst))
  have flag:=equals index (old.then_ (selected.reindex Sigma.fst))
  have dl':N q (fun z=>((exchange (t z.1) (u z.1) z.2).1).val):=by
    apply (chooseN flag dr dl).congr;intro z;dsimp only
    simp only [decide_eq_true_eq,Fin.val_inj,Function.comp_apply,left_digit,right_digit]
    by_cases eq_:z.2=t z.1
    · rw [if_pos eq_,exchange,show Function.update (u z.1) (t z.1) ((u z.1) (t z.1)).swap z.2=((u z.1) (t z.1)).swap from eq_.symm ▸ Function.update_self ..,eq_];rfl
    · simp [exchange,eq_]
  have dr':N q (fun z=>((exchange (t z.1) (u z.1) z.2).2).val):=by
    apply (chooseN flag dl dr).congr;intro z;dsimp only
    simp only [decide_eq_true_eq,Fin.val_inj,Function.comp_apply,left_digit,right_digit]
    by_cases eq_:z.2=t z.1
    · rw [if_pos eq_,exchange,show Function.update (u z.1) (t z.1) ((u z.1) (t z.1)).swap z.2=((u z.1) (t z.1)).swap from eq_.symm ▸ Function.update_self ..,eq_];rfl
    · simp [exchange,eq_]
  let val:=fun x=>exchange (t x) (u x)
  have lnew:=assemble s C raw (fun x i=>(val x i).1) dl'
  have rnew:=assemble s C raw (fun x i=>(val x i).2) dr'
  exact plus rnew (mul (Scope.Input.words_ s C raw) lnew)

end Paper7.MainUniform.Walk
#print axioms Paper7.MainUniform.Walk.swapped
#print axioms Paper7.MainUniform.Walk.neighbor
