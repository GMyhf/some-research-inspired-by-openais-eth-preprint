import Paper7.NormalBarrierSparseWalshCITapeQuotaWorker

/-! The saturating counter runs over an arbitrary-length ordinary row
file. Both the complete state and each emission stay within a linear
bound in the maximum individual record length. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Quota
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform.Numbers

def chosen (s:State):List Row→List Word
  | []=>[]
  | r::rs=>(if keep s r then [r.payload] else [])++chosen (next_ s r) rs
def source (xs:List Row):=Scratch.Map.records (xs.map file)
def result (xs:List Row):=Scratch.Map.records (chosen initial xs)
theorem output_eq (s:State) (xs:List Row):(TapeFold.process spec s xs).2=Scratch.Map.records (chosen s xs) := by
  induction xs generalizing s with
  | nil=>rfl
  | cons r rs ih=>
    change output s r++(TapeFold.process spec (next_ s r) rs).2=_
    rw [ih,chosen];cases h:keep s r <;>simp [output,h,Scratch.Map.records]
theorem stateLength (s:State):(store s).length=2*s.key.length+3*s.w+2:=by
  simp only [store,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,SignedGroup.word,encode_length];omega
theorem rowLength (r:Row):(file r).length=2*r.key.length+4*r.w+r.payload.length+3:=by
  simp only [file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,SignedGroup.word,encode_length];omega
theorem sizes (M:ℕ) (s:State) (xs:List Row) (st:(store s).length≤2*M+5) (bound:∀r∈xs,(file r).length≤M):
    TapeFold.sizes spec (2*M+5) s xs := by
  induction xs generalizing s with
  | nil=>exact st
  | cons r rs ih=>
    have h:=bound r List.mem_cons_self;have z:=rowLength r
    refine ⟨st,by change (file r).length≤_;omega,?_,ih (next_ s r) ?_ (fun x hx=>bound x (List.mem_cons_of_mem _ hx))⟩
    · change (output s r).length≤_;cases eq_:keep s r <;>simp only [output,eq_,Bool.false_eq_true,if_false,List.length_nil,
        if_true,Scratch.Map.record,List.length_append,Scratch.Map.pairs_size,List.length_singleton] <;>omega
    · rw [stateLength];change 2*r.key.length+3*r.w+2≤_;omega
theorem physical:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(M:ℕ) (rs:List Row),(∀r∈rs,(file r).length≤M)→
    ∃t≤((source rs).length+1)*(A*(M+1)^e),FileCall.Returns D o (Fields.word (source rs)) (Fields.word (result rs)) t t := by
  let h:=Scratch.Map.record (store initial)
  obtain ⟨F,j,H,pre⟩:=FixedPrefix.run h
  obtain ⟨D,i,A,e,run⟩:=TapeFold.input_time spec machine
  have poly:PolyBound (fun m=>H+1+(h.length+1)*(A*(2*m+5+1)^e)):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,rate⟩:=poly
  refine ⟨call F j D,slot j i,K,k,?_⟩;intro M rs bound
  obtain ⟨u,pu,su⟩:=pre (source rs)
  obtain ⟨v,pv,sv⟩:=run (2*M+5) initial rs (sizes M initial rs (by rw [stateLength];change 2*0+3*0+2≤_;omega) bound) (Nat.zero_le _) (Nat.zero_le _)
  have eq_:h++source rs=TapeFold.file spec initial rs:=rfl
  rw [eq_] at su
  have out:TapeFold.result spec initial rs=result rs:=by
    change []++((TapeFold.process spec initial rs).2++[])=_;rw [List.nil_append,List.append_nil,output_eq];rfl
  rw [out] at sv
  obtain ⟨z,pz,sz⟩:=FileCall.executed F j D i _ _ _ _ _ _ _ su sv
  let n:=(source rs).length+1;let a:=A*(2*M+5+1)^e
  have vol:(TapeFold.file spec initial rs).length+1≤n*(h.length+1):=by
    rw [←eq_,List.length_append];change _≤((source rs).length+1)*(h.length+1);nlinarith [Nat.zero_le ((source rs).length*h.length)]
  have fee:v≤n*((h.length+1)*a):=by rw [←Nat.mul_assoc];exact pv.trans (Nat.mul_le_mul_right _ vol)
  refine ⟨z,le_trans ?_ (Nat.mul_le_mul_left n (rate M)),TapeSort.clock sz⟩
  change u≤n*H at pu;change z≤n*(H+1+(h.length+1)*a)
  rw [Nat.mul_add n (H+1),Nat.mul_add n H,Nat.mul_one];have pos:0<n:=Nat.succ_pos _;omega
theorem stage {α:Type} (s:α→Word) (M:α→ℕ) (rs:α→List Row) (width:N s M) (fit:∀p,∀r∈rs p,(file r).length≤M p):
    LinearPipeline.Stage s (source∘rs) (result∘rs) := by
  obtain ⟨D,o,A,e,go⟩:=physical;obtain ⟨J,j,dim⟩:=LinearPipeline.shortNat width
  have poly:PolyBound (fun n=>A*(J*(n+1)^j+1)^e):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨G,g,rate⟩:=poly
  refine ⟨D,o,G,g,?_⟩;intro p
  obtain ⟨u,pu,run⟩:=go (M p) (rs p) (fit p)
  exact ⟨u,pu.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ (dim p)) e)).trans (rate _))),run⟩

end Paper7.NormalBarrier.SparseWalshCI.Quota
#print axioms Paper7.NormalBarrier.SparseWalshCI.Quota.stage

