import Paper7.WilliamsTableauControl

noncomputable section
namespace Paper7.WilliamsTableau
open WilliamsHierarchy WordSimulation.MultiTape MainUniform MainUniform.Numbers MainUniform.SparseLogic
open NativeDfsControl NativeDfsControl.Files
namespace Fields
theorem oneEqual {α:Type} {s:α→Word} {w a b:α→ℕ} (width:N s w) (aa:∀x,a x<2^(w x)) (bb:∀x,b x<2^(w x))
    (left:B s w a) (right:B s w b):Test s (fun x=>a x+1=b x):=by
  have exp (x:α):2^(w x)<2^(w x+1):=Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have fit (x:α):a x+1<2^(w x+1):=(Nat.succ_le_of_lt (aa x)).trans_lt (exp x)
  have ones:B s (fun x=>w x+1) (fun _=>1):=unary (fun x=>(Nat.one_le_two_pow).trans_lt (exp x)) (plus width (const s 1)) (const s 1)
  exact equal fit (fun x=>(bb x).trans (exp x)) (add fit (wider aa left) ones) (wider bb right)
end Fields
namespace Access
variable {α:Type} {s:α→Word} {I:α→Instance}
theorem readCell (p:Program) (src:Computes s (Instance.source∘I)) (t:(x:α)→Cell (I x).h) (z:(x:α)→Cell (I x).d)
    (ts:Fields.B s (Instance.h∘I) (fun x=>(t x).val)) (zs:Fields.B s (Instance.d∘I) (fun x=>(z x).val)):
    Test s (fun x=>((I x).row p (t x)).reads (z x)):=by
  apply Fixed.every;intro i
  apply imp
  · apply replace (Fields.equal (fun x=>(((I x).row p (t x)).head i).isLt) (fun x=>(z x).isLt) (head p src t ts i) zs)
    intro x;exact Fin.ext_iff.symm
  · apply Fixed.every;intro b;exact Fixed.bitEq (seen p src t ts i b) (cell_ p src t z ts zs i b)
theorem motion_iff (r s:Row p d) (R:ℕ) (i):
    pos R (s.head i)=pos R (r.head i)+displacement (r.act.move i) ↔
      ((r.act.move i=0→(s.head i).val+1=(r.head i).val) ∧
      (r.act.move i=1→(s.head i).val=(r.head i).val) ∧ (r.act.move i=2→(r.head i).val+1=(s.head i).val)):=by
  generalize r.act.move i=m;fin_cases m <;>simp [pos,displacement] <;>omega
theorem advanceCell (p:Program) (src:Computes s (Instance.source∘I)) (t u:(x:α)→Cell (I x).h) (z:(x:α)→Cell (I x).d)
    (ts:Fields.B s (Instance.h∘I) (fun x=>(t x).val)) (us:Fields.B s (Instance.h∘I) (fun x=>(u x).val))
    (zs:Fields.B s (Instance.d∘I) (fun x=>(z x).val)):
    Test s (fun x=>((I x).row p (t x)).next ((I x).row p (u x)) (I x).T (z x)):=by
  let r:=fun x=>(I x).row p (t x);let v:=fun x=>(I x).row p (u x)
  apply and_
  · apply replace (Fixed.every (fun x i=>(v x).reg i=(r x).act.register i)
      (fun i=>Fixed.bitEq (reg p src u us i) (action p src t ts (fun a=>a.register i))))
    intro x;exact funext_iff.symm
  apply and_
  · apply Fixed.every;intro i
    have curr:=head p src t ts i;have next_:=head p src u us i
    have aa:=fun x=>(r x).head i |>.isLt
    have bb:=fun x=>(v x).head i |>.isLt
    have dir (j:Fin 3):Test s (fun x=>(r x).act.move i=j):=
      (action p src t ts (fun a=>decide (a.move i=j))).congr (fun x=>by simp only [same,r])
    apply replace (and_ (imp (dir 0) (Fields.oneEqual (dSize src) bb aa next_ curr))
      (and_ (imp (dir 1) (Fields.equal bb aa next_ curr)) (imp (dir 2) (Fields.oneEqual (dSize src) aa bb curr next_))))
    intro x;exact (motion_iff (r x) (v x) (I x).T i).symm
  · apply Fixed.every;intro i;apply Fixed.every;intro b
    have test:=Fields.equal (fun x=>(z x).isLt) (fun x=>((r x).head i).isLt) zs (head p src t ts i)
    have mux:=Loops.choose test (action p src t ts (fun a=>a.write i b)) (cell_ p src t z ts zs i b)
    have ans:Computes s (fun x=>[if z x=(r x).head i then (r x).act.write i b else (r x).tape i (z x) b]):=by
      apply mux.congr;intro x;by_cases eq_:z x=(r x).head i
      · simp only [truth,Fin.ext_iff.mp eq_,decide_true,if_true,if_pos eq_,r]
      · have noVal:(z x).val≠((r x).head i).val:=fun h=>eq_ (Fin.ext h)
        simp [yes,noVal,eq_];rfl
    exact Fixed.bitEq (cell_ p src u z us zs i b) ans
end Access
end Paper7.WilliamsTableau
#print axioms Paper7.WilliamsTableau.Access.advanceCell
