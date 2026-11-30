import Paper7.NormalBarrierSparseWalshCITapeSignedLayout

/-! One ordinary run formats, stably sorts and sums an unsorted file
of signed binary bucket contributions. The number of records enters
the true tape clock linearly. Address and coefficient widths enter
only the short-word polynomial. -/
namespace Paper7.NormalBarrier.SparseWalshCI.SignedGroup
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def source (w k:ℕ) (rs:List Entry):=TapeFold.file TapeSort.setup k (rs.map (ticket w))
def result (w k:ℕ) (rs:List Entry):=Scratch.Map.records (((sums none (arranged rs k)).map (wire w)).map TapeGroup.bytes)

theorem buckets : ∃D:Decider,∃o:Fin D.k,∃P e:ℕ,∀(w k:ℕ) (rs:List Entry),
    (∀r∈rs,r.1.length=k)→∃t≤(rs.length+1)*(P*(k+w+1)^e),
      FileCall.Returns D o (Fields.word (source w k rs)) (Fields.word (result w k rs)) t t := by
  obtain ⟨S,i,A,a,sort⟩:=TapeSort.sorted
  let head_:=Scratch.Map.record (TapeGroup.data_ TapeGroup.initial)
  obtain ⟨F,j,B,prefix_⟩:=FixedPrefix.run head_
  obtain ⟨G,h,C,c,sum_⟩:=physical
  let SF:=call S i F
  let at_:=slot i j
  let wide:=fun m:ℕ=>8*m+40
  have poly:PolyBound (fun m=>wide m*(A*(wide m)^a)+wide m*B+wide m*(C*(wide m)^c)+2):=by
    dsimp only [wide];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨P,e,price⟩:=poly
  refine ⟨call SF at_ G,slot at_ h,P,e,?_⟩;intro w k rs uniform
  let list:=arranged rs k;let m:=k+w;let T:=wide m;let n:=rs.length
  let data:=Scratch.Map.records ((list.map (wire w)).map TapeGroup.bytes)
  let answer:=result w k rs
  let l:=(TapeRadix.file (rs.map (ticket w))).length
  let K:=2*k+w+1
  have fit:WeightBound k rs:=fun r h=>(uniform r h).le
  have small:WeightBound k list:=fun r h=>fit r ((perm rs k).mem_iff.mp h)
  have amt:list.length=n:=(perm rs k).length_eq
  have tickets:∀r∈rs.map (ticket w),r.1.length=k ∧ r.2.length≤K:=by
    intro r h;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp h
    exact ⟨uniform q hq,by change (TapeGroup.bytes (wire w q)).length≤K;rw [row_size,uniform q hq]⟩
  obtain ⟨t,pt,st⟩:=sort k K (rs.map (ticket w)) (by dsimp [K];omega) tickets
  rw [sorted_bytes] at st
  obtain ⟨u,pu,su⟩:=prefix_ data
  obtain ⟨v,pv,sv⟩:=sum_ w k list small
  obtain ⟨z,pz,sz⟩:=FileCall.executed S i F j _ _ _ _ _ _ _ st su
  obtain ⟨q,pq,sq⟩:=FileCall.executed SF at_ G h _ _ _ _ _ _ _ sz sv
  have large (r:ℕ) (le_:r≤T):n*r≤n*T:=Nat.mul_le_mul_left n le_
  have big:3*k+w+3≤T ∧ k+1≤T ∧ K+1≤T ∧ room w k+1≤T ∧ block w k+block w k≤T ∧ 13≤T:=by
    dsimp [T,wide,K,m,room,block];omega
  obtain ⟨bin,key,width,state,double,margin⟩:=big
  have lt:l≤n*T:=(encoded_volume w k rs fit).trans (large _ bin)
  have dims:l+k+1≤(n+1)*T:=by rw [Nat.add_mul,one_mul];omega
  have ts:t≤(n+1)*(T*(A*T^a)):=by
    apply pt.trans;rw [←Nat.mul_assoc (n+1) T (A*T^a)];exact Nat.mul_le_mul dims (Nat.mul_le_mul_left A (Nat.pow_le_pow_left width _))
  have read_:data.length≤n*block w k:=(volume w k list small).trans_eq (by rw [amt])
  have len:(sums none list).length≤n:=by simpa only [Option.toList_none,List.length_nil,zero_add,amt] using total_count none list
  have write_:answer.length≤n*block w k:=(volume w k (sums none list) (sum_keys k none list (by intro _ h;contradiction) small)).trans
    (Nat.mul_le_mul_right _ len)
  have two:=Nat.mul_le_mul_left n double
  rw [Nat.mul_add] at two
  have us:u≤(n+1)*(T*B):=by
    apply pu.trans;rw [←Nat.mul_assoc];apply Nat.mul_le_mul_right
    rw [Nat.add_mul,one_mul];omega
  have head_size:head_.length=9:=rfl
  change v≤((head_++data).length+answer.length+4)*(C*(room w k+1)^c) at pv
  have vol:(head_++data).length+answer.length+4≤(n+1)*T:=by rw [List.length_append,head_size,Nat.add_mul,one_mul];omega
  have vs:v≤(n+1)*(T*(C*T^c)):=by
    apply pv.trans;rw [←Nat.mul_assoc (n+1) T (C*T^c)];exact Nat.mul_le_mul vol (Nat.mul_le_mul_left C (Nat.pow_le_pow_left state _))
  refine ⟨q,le_trans ?_ (Nat.mul_le_mul_left (n+1) (price m)),TapeSort.clock sq⟩
  change q≤(n+1)*(T*(A*T^a)+T*B+T*(C*T^c)+2)
  rw [Nat.mul_add (n+1) _ 2,Nat.mul_add (n+1) _ (T*(C*T^c)),Nat.mul_add (n+1) _ (T*B)]
  omega

end Paper7.NormalBarrier.SparseWalshCI.SignedGroup
#print axioms Paper7.NormalBarrier.SparseWalshCI.SignedGroup.buckets

