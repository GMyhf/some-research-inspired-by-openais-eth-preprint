import Paper7.NativeDfsOriginalColors

noncomputable section
namespace Paper7.NativeDfsBudget.Original
open ModeLabels SelectedRows SelectedPacket NativePacketSum SelectedRecurrence NativeModeCount Rectangle
open scoped BigOperators

theorem digit_sum {C n:ℕ} (xs:List ℕ) (len:xs.length=C*n):
    (∑c:Fin C,∑j:Fin n,bits C n xs len c j)=xs.sum:=by
  let f:=fun p:Fin C×Fin n=>bits C n xs len p.1 p.2
  calc
    _=∑p:Fin C×Fin n,f p:=(Fintype.sum_prod_type f).symm
    _=∑i:Fin (C*n),f (finProdFinEquiv.symm i):=(finProdFinEquiv.symm.sum_comp f).symm
    _=_:=by rw [←List.sum_ofFn];exact congrArg List.sum (recovered xs len)

def actualDegree (s:Symbols B G) (β:Address s d n):ℕ:=∑p,∑g,(β p g).degree

theorem actual_sum (s:Symbols B G) (β:Address s d n):
    actualDegree s β=∑c:Color s d,∑j,exponent s β c j:=by
  simp only [actualDegree,Finsupp.degree_eq_sum,Fintype.sum_sigma,Fintype.sum_prod_type,exponent]
  rw [Finset.sum_comm]
theorem list_degree (s:Symbols B G) (β:Address s d n):(wire s β).sum=actualDegree s β:=by
  rw [←digit_sum (wire s β) (wire_len s β),actual_sum]
  exact sum_wire s β (fun _ k=>k) (fun _=>rfl)
theorem list_weight (s:Symbols B G) (β:Address s d n):
    cost (weights (B*2^(d+1)) n) (wire s β)=SelectedRecurrence.weight s β:=by
  rw [weighted _ (wire_len s β),weight_eq]
  exact sum_wire s β (fun j k=>(j.val+1)*k) (fun _=>Nat.mul_zero _)

def toList (s:Symbols B G) (β:PrintedMenu s d n m):
    candidates (B*2^(d+1)) n m:=by
  let A:=fromPick s β.val
  refine ⟨wire s A,List.mem_toFinset.mpr ((membership ..).mpr ⟨?_,?_,?_⟩)⟩
  · rw [length_weights,wire_len]
  · rw [list_degree,actual_sum,←pick_degree];exact β.property.1
  · rw [list_weight];exact Nat.le_of_lt_succ β.property.2

def valueAt (x:candidates (B*2^(d+1)) n m) (p:Place B d) (j:Fin n):ℕ:=
  bits _ _ x.val (feasible x).1 (finProdFinEquiv p) j

def Clean (s:Symbols B G) (x:candidates (B*2^(d+1)) n m):Prop:=
  ∀p:Place B d,¬Enabled s p→∀j:Fin n,valueAt x p j=0
abbrev Screened (s:Symbols B G) (d n m:ℕ):={x:candidates (B*2^(d+1)) n m // Clean s x}

theorem actual_at (s:Symbols B G) (β:PrintedMenu s d n m) (p:Place B d) (j:Fin n):
    valueAt (toList s β) p j=dense s (fromPick s β.val) p j:=by
  change bits _ _ (wire s _) _ _ _=_
  rw [read_wire,Equiv.symm_apply_apply]
def write (s:Symbols B G) (β:PrintedMenu s d n m):Screened s d n m:=
  ⟨toList s β,fun p no j=>by rw [actual_at,dense,dif_neg no]⟩

def address (s:Symbols B G) (x:candidates (B*2^(d+1)) n m):Address s d n:=
  fun p g=>Finsupp.equivFunOnFinite.symm (fun v:Target s p g d n=>valueAt x (p,v.1.val) v.2)

theorem read_dense (s:Symbols B G) (x:Screened s d n m) (p:Place B d) (j:Fin n):
    dense s (address s x.val) p j=valueAt x.val p j:=by
  by_cases h:Enabled s p
  · rw [dense,dif_pos h];rfl
  · rw [dense,dif_neg h,x.property p h j]

theorem original_list (s:Symbols B G) (x:Screened s d n m):wire s (address s x.val)=x.val.val:=by
  apply (congrArg List.ofFn ?_).trans (recovered x.val.val (feasible x.val).1)
  funext i
  let c:Fin (B*2^(d+1)):=(finProdFinEquiv.symm i).1;let j:Fin n:=(finProdFinEquiv.symm i).2
  change dense s (address s x.val) (finProdFinEquiv.symm c) j=bits _ _ x.val.val _ c j
  rw [read_dense,valueAt,Equiv.apply_symm_apply]

def give (s:Symbols B G) (A:Address s d n) (room:actualDegree s A≤m):Pick (Modes s d n) m:=
  fun b=>⟨A b.1 b.2,by
    exact (Finset.single_le_sum (f:=fun g:Fin G=>(A b.1 g).degree) (fun _ _=>Nat.zero_le _) (Finset.mem_univ b.2)).trans
      ((Finset.single_le_sum (f:=fun p:Fin B=>∑g:Fin G,(A p g).degree) (fun _ _=>Nat.zero_le _) (Finset.mem_univ b.1)).trans room)⟩
def read (s:Symbols B G) (x:Screened s d n m):PrintedMenu s d n m:=by
  let A:=address s x.val
  have eq_:wire s A=x.val.val:=original_list s x
  have d_:actualDegree s A≤m:=by rw [←list_degree,eq_];exact (feasible x.val).2.1
  have w_:SelectedRecurrence.weight s A≤n:=by rw [←list_weight,eq_];exact (feasible x.val).2.2
  refine ⟨give s A d_,?_,Nat.lt_succ_of_le w_⟩
  rw [pick_degree,←actual_sum];exact d_

def equivalence (s:Symbols B G) (d n m:ℕ):PrintedMenu s d n m≃Screened s d n m where
  toFun:=write s
  invFun:=read s
  left_inv β:=by
    apply Subtype.ext;funext b
    apply Subtype.ext;ext v
    let c:Color s d:=⟨b.2,b.1,v.1⟩
    change valueAt (toList s β) (b.1,v.1.val) v.2=_
    exact (actual_at s β _ _).trans (at_color s (fromPick s β.val) c v.2)
  right_inv x:=by
    apply Subtype.ext;apply Subtype.ext
    exact original_list s x

end Paper7.NativeDfsBudget.Original
#print axioms Paper7.NativeDfsBudget.Original.equivalence
