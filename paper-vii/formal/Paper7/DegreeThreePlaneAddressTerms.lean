import Paper7.DegreeThreePlaneAddressState

/-! The nested source ordinal scans compute the chronological phase
rank, the crossing set, its increasing-address offset, and the exact
number of occupied slots at the start of every phase. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Address
open scoped Classical BigOperators
open Finset Ordinals SourceAddress
variable {p:Input} {k:ℕ}
def bit (P:Prop):ℕ:=if P then 1 else 0
theorem bit_mul (P Q:Prop):bit P*bit Q=bit (P∧Q):=by by_cases p:P <;>by_cases q:Q <;>simp [bit,p,q]
theorem sum_bits (f:A p→Prop):(∑j,bit (f j))=(Finset.univ.filter f).card:=by
  simp [bit,Finset.sum_boole]
theorem bit_test (f:A p→Prop):((∑j,bit (f j))=0) ↔ ∀j,¬f j:=by
  rw [sum_bits,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  simp
theorem weighted (P:Prop) (x:ℕ):bit P*x=if P then x else 0:=by by_cases h:P <;>simp [bit,h]
theorem eval_prior (v:Vars k p) (i j:Fin k):(prior i j).eval p v= bit (key p (v i)<key p (v j)):=by
  simp only [prior,flag,less,key_,plus_,mul_,count,Ordinals.owner,elt,index,key,num,bit,decide_eq_true_eq]
  split_ifs <;> simp_all
theorem eval_crossed (v:Vars k p) (i j:Fin k):(crossed_ i j).eval p v=bit (cuts p (v i) (v j)):=by
  change (prior j i).eval p v *(flag (elt j) (elt i)).eval p v=_
  rw [eval_prior]
  have h:(flag (elt j) (elt i)).eval p v=bit ((v j).val<(v i).val):=by
    simp only [flag,less,elt,index,num,bit,decide_eq_true_eq]
    split_ifs <;> simp_all
  rw [h,bit_mul];rfl
theorem eval_ordinal (v:Vars k p) (i:Fin k):(ordinal_ i).eval p v=(rank p (v i)).val:=by
  change (∑j,(prior 0 i.succ).eval p (Fin.cons j v))=_
  simp only [eval_prior,Fin.cons_zero,Fin.cons_succ,sum_bits,rank,under]
  apply congrArg Finset.card;ext j;simp
theorem eval_count (v:Vars k p) (i:Fin k):(count_ i).eval p v=C p (v i):=by
  change (∑j,(crossed_ i.succ 0).eval p (Fin.cons j v))=_
  simp only [eval_crossed,Fin.cons_zero,Fin.cons_succ,sum_bits,C,cross]
theorem eval_offset (v:Vars k p) (i j:Fin k):(earlier i j).eval p v=offset p (v i) (v j):=by
  change (∑a,(crossed_ i.succ 0).eval p (Fin.cons a v)*(flag (elt 0) (elt j.succ)).eval p (Fin.cons a v))=_
  have h (a:A p):(flag (elt 0) (elt j.succ)).eval p (Fin.cons a v)=bit (a<v j):=by
    simp only [flag,less,elt,index,Fin.cons_zero,Fin.cons_succ,num,bit,decide_eq_true_eq]
    by_cases l:a<v j
    · simp [l,show a.val<(v j).val from l]
    · simp [l,show ¬a.val<(v j).val from l]
  simp only [h,eval_crossed,Fin.cons_zero,Fin.cons_succ,bit_mul,sum_bits,offset,cross,Finset.filter_filter]
  apply congrArg Finset.card;ext a;simp
theorem eval_size (v:Vars k p) (i:Fin k):(slots i).eval p v=sizeAt p (rank p (v i)).val:=by
  change firstM p+(∑a,(prior 0 i.succ).eval p (Fin.cons a v)*(14+72*(count_ 0).eval p (Fin.cons a v)))=_
  simp only [eval_prior,Fin.cons_zero,Fin.cons_succ,eval_count,weighted,sizeAt,active,Finset.sum_filter,and_true]
  apply congrArg (firstM p+·);apply Finset.sum_congr rfl;intro j _
  by_cases e:key p j<key p (v i)
  · simp [e,show (rank p j).val<(rank p (v i)).val from (rank_cmp ..).mpr e]
  · simp [e,show ¬(rank p j).val<(rank p (v i)).val from fun h=>e ((rank_cmp ..).mp h)]
theorem eval_delta (v:Vars k p) (i j:Fin k) (r:Fin 4):(delta i j r).eval p v=4*offset p (v i) (v j)+r.val:=by
  change 4*(earlier i j).eval p v+r.val=_;rw [eval_offset]
theorem eval_reuse (v:Vars k p) (i j:Fin k):(reuse i j).eval p v=
    bit (v j∈active p (rank p (v i)).val (fun a=>Compiler.owner p a=Compiler.owner p (v i))):=by
  change (prior j i).eval p v*(same (Ordinals.owner j) (Ordinals.owner i)).eval p v=_
  rw [eval_prior];have h:(same (Ordinals.owner j) (Ordinals.owner i)).eval p v=bit (Compiler.owner p (v j)=Compiler.owner p (v i)):=by
    simp only [same,equal,Ordinals.owner,num,bit,decide_eq_true_eq,Fin.val_inj]
    split_ifs <;>simp_all
  rw [h,bit_mul];apply congrArg bit;apply propext;rw [mem_active];exact and_congr_left' (rank_cmp p _ _).symm
theorem eval_recuts (v:Vars k p) (i j h:Fin k):(recuts i j h).eval p v=
    bit (v h∈active p (rank p (v i)).val (fun a=>cuts p a (v j))):=by
  change (prior h i).eval p v*(crossed_ h j).eval p v=_
  rw [eval_prior,eval_crossed,bit_mul];apply congrArg bit;apply propext;rw [mem_active];exact and_congr_left' (rank_cmp p _ _).symm
end Paper7.DegreeThreeHamiltonian.PlaneCross.Address
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.eval_size
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.eval_recuts

