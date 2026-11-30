import Paper7.CircuitLanguageResidueComparisons

/-! Four unsigned comparisons check the admissible modulus, the
remainder range and exact equality with the widened sum-product.
Every asserted bit is an ordinary row evaluation on actual operands. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueArithmetic
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
structure Loaded (m : ℤ→Bool) (w p z r y : ℕ) : Prop where
  modulus : view m 0 w=BitStream.low w p []
  quotient : view m w w=BitStream.low w z []
  residue : view m (2*w) w=BitStream.low w r []
  target : view m (3*w) w=BitStream.low w y []
  one : view m (4*w) w=BitStream.low w 1 []

def checks (w : ℕ) : List Check:=[⟨4*w,0,true⟩,⟨2*w,0,true⟩,⟨3*w,sumCell w,false⟩,⟨sumCell w,3*w,false⟩]
def program (w : ℕ) := arithmetic w++(setCarry (stop w) true::compute w (stop w) (checks w))
def tests (w : Term k) : List (Test k):=[⟨(.constant 4 : Term k).times w,.constant 0,true⟩,
  ⟨(.constant 2 : Term k).times w,.constant 0,true⟩,⟨(.constant 3 : Term k).times w,total w,false⟩,
  ⟨total w,(.constant 3 : Term k).times w,false⟩]
def checkFamily (w : Term k) : Family k := .seq (code w)
  (.seq (gateTemplate (.constant 0) (.constant 0) (last_ w) (fun _ _=>true)) (templateChecks w (last_ w) (tests w)))

theorem family_rows (w : Term k) (v : Fin k→ℕ) : (checkFamily w).rows v=program (w.eval v) := by
  simp only [checkFamily,Family.rows,template,gateTemplate,checks_template,tests,Test.at_,List.map_cons,List.map_nil,
    last_,total,prod,acc_term,start,Term.times_value,Term.plus,Term.eval,Bin.eval,program,checks,setCarry,sumCell,productCell,base,stop,
    List.singleton_append];rfl

theorem correct (s p z r y : ℕ) (m : ℤ→Bool)
    (hp : p<2^s) (hz : z<2^s) (hr : r<2^s) (hy : y<2^s)
    (data : Loaded m (ResidueCertificate.width s) p z r y) :
    let w:=ResidueCertificate.width s
    rows 0 m (program w) (stop w)=true ↔ 1<p ∧ r<p ∧ p*z+r=y := by
  let w:=ResidueCertificate.width s
  let S:=stop w
  let D:=base w
  let sum_:=sumCell w
  let n:=p*z+r
  let bank:=rows 0 m (arithmetic w)
  let seed:=writeRow 0 bank (setCarry S true)
  let value:=fun (i : ℕ)=>if i=0 then p else if i=2*w then r else if i=3*w then y else if i=4*w then 1 else n
  have pos : 0<w:=Nat.succ_pos _
  have base_le : D≤sum_:=by dsimp [D,sum_,sumCell,productCell,acc,base];omega
  have end_ : sum_+w=S:=rfl
  have one_cap : 1<2^w:=by exact Nat.one_lt_two_pow pos.ne'
  have ps:=ResidueCertificate.low s p hp
  have zs:=ResidueCertificate.low s z hz
  have rs:=ResidueCertificate.low s r hr
  have ys:=ResidueCertificate.low s y hy
  have total_:=ResidueCertificate.fits s p z r hp hz hr
  obtain ⟨got,unchanged⟩:=computed w p z r m zs data.modulus data.quotient data.residue
  have before (j : ℕ) (le : j<S) : seed j=bank j:=by
    simp only [seed,setCarry,gate_value,if_neg (by omega : (j:ℤ)≠S)]
  have prev (a : ℕ) (le : a+w≤D) : view seed a w=view m a w :=
    (below_view bank seed S a w before (by omega)).trans (below_view m bank D a w unchanged le)
  have loD : 5*w=D:=rfl
  have zero : value 0=p:=by simp [value]
  have residue : value (2*w)=r:=by simp [value,show 2*w≠0 by omega]
  have target : value (3*w)=y:=by simp [value,show 3*w≠0 by omega,show 3*w≠2*w by omega]
  have one : value (4*w)=1:=by simp [value,show 4*w≠0 by omega,show 4*w≠2*w by omega,show 4*w≠3*w by omega]
  have sumv : value sum_=n:=by
    simp [value,show sum_≠0 by omega,show sum_≠2*w by omega,show sum_≠3*w by omega,show sum_≠4*w by omega]
  have seen0:=(prev 0 (by omega)).trans data.modulus
  have seen2:=(prev (2*w) (by omega)).trans data.residue
  have seen3:=(prev (3*w) (by omega)).trans data.target
  have seen4:=(prev (4*w) (by omega)).trans data.one
  have seen : view seed sum_ w=BitStream.low w n []:=(below_view bank seed S sum_ w before end_.le).trans got
  have ok : ∀c∈checks w,c.good seed value w S := by
    intro c h
    simp only [checks,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨by dsimp;omega,by dsimp;omega,one ▸ one_cap,zero ▸ ps,one ▸ seen4,zero ▸ seen0⟩
    · exact ⟨by dsimp;omega,by dsimp;omega,residue ▸ rs,zero ▸ ps,residue ▸ seen2,zero ▸ seen0⟩
    · exact ⟨by dsimp;omega,end_.le,target ▸ ys,sumv ▸ total_,target ▸ seen3,sumv ▸ seen⟩
    · exact ⟨end_.le,by dsimp;omega,sumv ▸ total_,target ▸ ys,sumv ▸ seen,target ▸ seen3⟩
  have all_:= (compare_all (checks w) w S seed value ok).1
  have init : seed S=true:=by simp [seed,setCarry,gate_value]
  change rows 0 m (arithmetic w++(setCarry S true::compute w S (checks w))) S=true↔_
  rw [rows_append]
  change rows 0 seed (compute w S (checks w)) S=true↔_
  rw [all_,init]
  change (((decide (value (4*w)<value 0)==true) && ((decide (value (2*w)<value 0)==true) &&
    ((decide (value (3*w)<value sum_)==false) && ((decide (value sum_<value (3*w))==false)&&true))))=true) ↔ _
  rw [one,zero,residue,target,sumv]
  simp [n]
  omega

end Paper7.CircuitLanguages.Preparation.ResidueArithmetic
#print axioms Paper7.CircuitLanguages.Preparation.ResidueArithmetic.correct
