import Paper7.CircuitBlocksD2CandidateFiles
import Paper7.CircuitBlocksD2MeasuredBranch
import Paper7.NativeDfsLeafProductLoop

noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem item (D:Decider) (o:Fin D.k):∃Z:Decider,∃k:Fin Z.k,∃A e:ℕ,∀(j:Item) (f:ℕ→ℕ) (T W:ℕ),
    (odd j.q=true→∃t≤T,FileCall.Returns D o (Fields.word (candidate j)) (Fields.word (incoming j f)) t W)→
    let P:=A*((request j).length+(incoming j f).length+1)^e
    ∃t≤P+T,FileCall.Returns Z k (Fields.word (request j)) (Fields.word (if odd j.q then emitted j f else [])) t (P+W):=by
  obtain ⟨E,r,B,b,call_⟩:=callback (formed.reindex (fun x:Item×(ℕ→ℕ)=>x.1)) returned D o
  obtain ⟨Z,k,C,c,choose⟩:=guarded request (fun j=>odd j.q) tagged E r
  have fee:PolyBound (fun n=>C*(n+1)^c+B*(n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨Z,k,A,e,?_⟩
  intro j f T W input
  let n:=(request j).length+(incoming j f).length;let Q:=B*(n+1)^b;let H:=C*((request j).length+1)^c;let P:=A*(n+1)^e
  have cap:H+Q≤P:=Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right ..) 1) c)) _) (pay n)
  have run_:∃u≤Q+T,odd j.q=true→FileCall.Returns E r (Fields.word (request j)) (Fields.word (emitted j f)) u (Q+W):=by
    by_cases active:odd j.q=true
    · obtain ⟨t,ht,actual⟩:=input active
      obtain ⟨u,hu,ok⟩:=call_ (j,f) t W actual
      exact ⟨u,hu.trans (Nat.add_le_add_left ht Q),fun _=>ok⟩
    · exact ⟨0,Nat.zero_le _,fun yes=>False.elim (active yes)⟩
  obtain ⟨u,hu,work⟩:=run_
  obtain ⟨t,ht,out⟩:=choose j (emitted j f) u (Q+W) work
  change t≤H+u at ht
  refine ⟨t,by change t≤P+T;omega,space_mono out ?_⟩
  change H+(Q+W)≤P+W;omega

def limit (n:ℕ):=16*(n+2)^2+1
def rowSize (n:ℕ):=2*n+limit n+1+(n+1)*(1+n*limit n)+1
theorem scale_bounds (u:Source):let n:=(bare u).length
    u.M≤n ∧ u.l+u.r≤n ∧ N u≤limit n ∧ (batchInput u).length=2*n+N u+1:=by
  let n:=(bare u).length
  have size:n=(u.B+u.M+u.l+u.r+u.raw.length+u.raw.length+1)*8:=by
    dsimp only [n,bare,Fields.bits];rw [List.length_ofFn,original_length]
  have small:u.B≤n:=by omega
  refine ⟨by omega,by omega,?_,?_⟩
  · change 16*(u.B+2)^2+1≤16*(n+2)^2+1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _
  · rw [batchInput,NativeDfsLeaf.Product.pair_size];simp only [tally,List.length_replicate]
theorem row_bound (u:Source) (q:ℕ) (f:ℕ→ℕ) (small:q<N u):
    (request ⟨u,q⟩).length+(incoming ⟨u,q⟩ f).length+1≤rowSize (bare u).length:=by
  let n:=(bare u).length
  obtain ⟨m,v,cut,_⟩:=scale_bounds u
  change N u≤limit n at cut
  have qc:q≤limit n:=(Nat.le_of_lt small).trans cut
  have ls:1+(u.l+u.r)*(q-2)≤1+n*limit n:=Nat.add_le_add_left (Nat.mul_le_mul v ((Nat.sub_le q 2).trans qc)) 1
  have reply:(incoming ⟨u,q⟩ f).length≤(n+1)*(1+n*limit n):=(lowFile_size (u.M+1) _ f).le.trans (Nat.mul_le_mul (Nat.add_le_add_right m 1) ls)
  have prefix_:(request ⟨u,q⟩).length=2*n+q+1:=by rw [request,NativeDfsLeaf.Product.pair_size];simp only [tally,List.length_replicate];rfl
  change _≤2*n+limit n+1+(n+1)*(1+n*limit n)+1;omega

end Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured.item
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured.row_bound
