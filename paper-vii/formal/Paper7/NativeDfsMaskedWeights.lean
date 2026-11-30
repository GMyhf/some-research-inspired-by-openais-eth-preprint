import Paper7.NativeDfsOriginalMenu

/-! For a noncrossing packet the actual initialization writes a digit
weight one greater than the entire budget. A disabled digit can then
only be zero. No completed assignment needs a separate rejection. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked
open Rectangle Original ModeLabels SelectedRows
open scoped BigOperators

def weight (on:Fin C→Bool) (i:Fin (C*n)):ℕ:=if on (finProdFinEquiv.symm i).1 then label i else n+1
def weights (on:Fin C→Bool) (n:ℕ):List ℕ:=List.ofFn (@weight C n on)
def allowed (on:Fin C→Bool) (x:candidates C n m):Prop:=∀(c:Fin C),on c=false→∀j:Fin n,bits _ _ x.val (feasible x).1 c j=0

theorem bound (on:Fin C→Bool) (n:ℕ) (i:Fin (C*n)):weight on i≤n+1:=by
  have le:label i≤n:=(finProdFinEquiv.symm i).2.isLt
  unfold weight;split <;>omega

theorem weighted (on:Fin C→Bool) (n:ℕ) (xs:List ℕ) (len:xs.length=C*n):
    cost (weights on n) xs=∑c:Fin C,∑j:Fin n,(if on c then j.val+1 else n+1)*bits C n xs len c j:=by
  let f:=bits C n xs len
  let D:=fun p:Fin C×Fin n=>(if on p.1 then p.2.val+1 else n+1)*f p.1 p.2
  calc
    _=cost (weights on n) (List.ofFn (fun i:Fin (C*n)=>f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)):=by rw [recovered xs len]
    _=∑i:Fin (C*n),D (finProdFinEquiv.symm i):=ofFn_cost _ _
    _=∑p:Fin C×Fin n,D p:=finProdFinEquiv.symm.sum_comp D
    _=_:=Fintype.sum_prod_type D

theorem membership_ (on:Fin C→Bool) (xs:List ℕ) (n m:ℕ):
    xs∈entries (weights on n) n m ↔ ∃x:candidates C n m,x.val=xs ∧ allowed on x:=by
  constructor
  · intro yes;obtain ⟨len,deg,budget⟩:=(membership ..).mp yes
    have full:xs.length=C*n:=len.trans List.length_ofFn
    have total:cost (Rectangle.weights C n) xs≤n:=by
      rw [Rectangle.weighted xs full];apply le_trans _ budget;rw [weighted on n xs full]
      apply Finset.sum_le_sum;intro c _;apply Finset.sum_le_sum;intro j _
      apply Nat.mul_le_mul_right;cases mark:on c <;>simp [j.isLt.le]
    let x:candidates C n m:=⟨xs,List.mem_toFinset.mpr ((membership ..).mpr ⟨full.trans (length_weights C n).symm,deg,total⟩)⟩
    refine ⟨x,rfl,?_⟩;intro c off j
    let F:=fun (p:Fin C) (i:Fin n)=>(if on p then i.val+1 else n+1)*bits C n xs full p i
    have one:F c j≤∑h:Fin n,F c h:=Finset.single_le_sum (f:=F c) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
    have row:(∑i:Fin n,F c i)≤∑p:Fin C,∑i:Fin n,F p i:=Finset.single_le_sum (f:=fun p=>∑i:Fin n,F p i) (fun _ _=>Nat.zero_le _) (Finset.mem_univ c)
    have fee:(n+1)*bits C n xs full c j≤n:=by
      rw [weighted on n xs full] at budget
      simpa only [F,off,Bool.false_eq_true,if_false] using (one.trans (row.trans budget))
    by_contra nz;have nz':0<bits C n xs full c j:=Nat.pos_of_ne_zero nz
    exact (Nat.not_succ_le_self n) ((Nat.le_mul_of_pos_right _ nz').trans fee)
  · rintro ⟨x,rfl,h⟩;obtain ⟨len,deg,budget⟩:=feasible x
    refine (membership ..).mpr ⟨len.trans List.length_ofFn.symm,deg,?_⟩
    rw [weighted on n x.val len];rw [Rectangle.weighted x.val len] at budget
    apply le_trans _ budget;apply Finset.sum_le_sum;intro c _;apply Finset.sum_le_sum;intro j _
    cases mark:on c
    · rw [if_neg (by decide:false=true→False),h c mark j,Nat.mul_zero,Nat.mul_zero]
    · exact le_rfl

def on (s:Symbols B G) (d:ℕ) (c:Fin (B*2^(d+1))):Bool:=decide (Enabled s (finProdFinEquiv.symm c))
theorem original (s:Symbols B G) (xs:List ℕ) (d n m:ℕ):
    xs∈entries (weights (on s d) n) n m↔∃p:Screened s d n m,p.val.val=xs:=by
  rw [membership_];constructor
  · rintro ⟨x,rfl,h⟩;refine ⟨⟨x,?_⟩,rfl⟩;intro p disabled j
    apply h (finProdFinEquiv p) _ j
    simpa only [on,Equiv.symm_apply_apply,decide_eq_false_iff_not] using disabled
  · rintro ⟨⟨x,h⟩,rfl⟩;refine ⟨x,rfl,?_⟩;intro c off j
    have no:¬Enabled s (finProdFinEquiv.symm c):=of_decide_eq_false off
    simpa only [valueAt,Equiv.apply_symm_apply] using h (finProdFinEquiv.symm c) no j
end Paper7.NativeDfsBudget.Masked
#print axioms Paper7.NativeDfsBudget.Masked.original
